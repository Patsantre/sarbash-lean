import Dogma.ServiceStageRights

set_option autoImplicit false






namespace Dogma.Exchange.Batch.StageExchange
open ServiceStage (View Row Assigned)
open StagePrices (Ledger visible entries numbers)
open TierPrice (total)

structure Input extends ServiceStage.File where
  interlocked : Bool

def Input.work (f : Input) : Bond := f.a.order.cash
def Input.link (f : Input) : Pair := ⟨f.a.order.lot, f.work, f.interlocked⟩

def objects : Object → Object → Bool
  | .service _, .work _ => true
  | _, _ => false


def valid (f : Input) :=
  pair f.link && objects f.a.order.lot.object f.work.object &&
  f.a.order.lot.conduct == .doAct && f.work.conduct == .doAct &&
  f.a.order.sequence == .calendar && divisible f.a.order &&
  f.a.base.conversion == .unknown && decide (0 < f.a.qty) &&
  f.a.prices.length == f.a.qty && total f.a.prices == f.work.units &&
  f.a.prices.all (fun p => decide (0 < p))

def Terms (f : Input) :=
  Linked f.link ∧
  (∃ i j, f.a.order.lot.object = .service i ∧ f.work.object = .work j) ∧
  f.a.order.lot.conduct = .doAct ∧ f.work.conduct = .doAct ∧
  f.a.order.sequence = .calendar ∧ divisible f.a.order = true ∧
  f.a.base.conversion = .unknown ∧ 0 < f.a.qty ∧
  f.a.prices.length = f.a.qty ∧ total f.a.prices = f.work.units ∧
  ∀ p ∈ f.a.prices, 0 < p

theorem valid_iff (f) : valid f = true ↔ Terms f := by
  have kind (x y) : objects x y = true ↔ ∃ i j, x = .service i ∧ y = .work j := by
    cases x <;> cases y <;> simp [objects]
  simp [valid, Terms, pair_iff, kind, List.all_eq_true, and_assoc]



def journal (f : Input) (t : Moment) :=
  let xs := visible f.xs t
  if valid f && Trace.ordered xs && withinDay f.a.order (StagePrices.gross xs) t then
    StagePrices.run f.a f.ps [] xs
  else none

def History (f : Input) (t : Moment) (s : Ledger) :=
  let xs := visible f.xs t
  Terms f ∧ Trace.Admissible xs ∧ Daily f.a.order (StagePrices.gross xs) t ∧
    StagePrices.Steps f.a f.ps [] xs s

theorem journal_iff (f t s) : journal f t = some s ↔ History f t s := by
  simp only [journal, History, ← valid_iff, ← Trace.ordered_iff, ← calendar_iff,
    ← StagePrices.run_iff]
  split <;> rename_i g <;> simp only [Bool.and_eq_true, and_assoc] at g
  · simp [g.1, g.2.1, g.2.2]
  · exact iff_of_false (by simp) (fun h => g ⟨h.1,h.2.1,h.2.2.1⟩)

def snapshot (f : Input) (t : Moment) (s : Ledger) : View :=
  let rows := ServiceStage.arrange f.dates (numbers s) 1 f.a.prices
  ⟨⟨volume f.a.order.lot t (entries s), volume f.work t (entries s)⟩, rows.1, rows.2⟩

def read (f : Input) (t : Moment) : Option View :=
  (journal f t).bind fun s =>
  let w := snapshot f t s
  if w.kept.length = w.z.taken ∧ w.z.paid ≤ f.work.units then some w else none



def Facts (f : Input) (t : Moment) (w : View) :=
  (∃ s, History f t s ∧ Received f.a.order.lot t (entries s) w.z.taken ∧
    Received f.work t (entries s) w.z.paid) ∧
  Assigned f.dates (StagePrices.Retained f.xs t) 1 f.a.prices w.kept w.rest ∧
  w.kept.length = w.z.taken ∧ w.z.paid ≤ f.work.units

variable {f : Input} {t : Moment} {s : Ledger} {w : View}

theorem snapshot_iff (h : History f t s) :
    snapshot f t s = w ↔
    Received f.a.order.lot t (entries s) w.z.taken ∧
    Received f.work t (entries s) w.z.paid ∧
    Assigned f.dates (StagePrices.Retained f.xs t) 1 f.a.prices w.kept w.rest := by
  have mem := ServiceStage.retained_iff (f := f.toFile) h.2.2.2
  rcases w with ⟨⟨n,m⟩,l,r⟩
  have prod (z : List Row × List Row) : z = (l,r) ↔ z.1 = l ∧ z.2 = r := by
    cases z; simp
  simp only [snapshot,View.mk.injEq,Totals.mk.injEq,← received_iff,
    ← ServiceStage.arranged_iff mem,prod,and_assoc]

theorem read_iff (f t w) : read f t = some w ↔ Facts f t w := by
  constructor
  · cases j : journal f t with
    | none => simp [read,j]
    | some s =>
      simp only [read,j,Option.bind]
      split
      · rename_i ok
        rintro e
        cases Option.some.inj e
        have h := (journal_iff ..).mp j
        obtain ⟨x,y,a⟩ := (snapshot_iff h).mp rfl
        exact ⟨⟨s,h,x,y⟩,a,ok⟩
      · simp
  · rintro ⟨⟨s,h,x,y⟩,a,ok⟩
    simp only [read,(journal_iff ..).mpr h,Option.bind,(snapshot_iff h).mpr ⟨x,y,a⟩,
      if_pos ok]

theorem terms (h : Facts f t w) : Terms f := by
  obtain ⟨⟨_,a,_⟩,_⟩ := h
  exact a.1

theorem calendar (h : Facts f t w) : f.a.order.sequence = .calendar :=
  (terms h).2.2.2.2.1

theorem divided (h : Facts f t w) : divisible f.a.order = true :=
  (terms h).2.2.2.2.2.1


theorem counted (h : Facts f t w) :
    ∃ s, History f t s ∧ StagePrices.Counted f.a t s w.sheet := by
  obtain ⟨_,_,_,_,_,_,_,_,len,_⟩ := terms h
  obtain ⟨⟨s,j,x,y⟩,a,n,m⟩ := h
  have mem := ServiceStage.retained_iff (f := f.toFile) j.2.2.2
  have byId := (StagePrices.group_iff (numbers s) 1 f.a.prices w.sheet.kept w.sheet.rest).mp
    (by rw [ServiceStage.forgetDates f.dates,(ServiceStage.arranged_iff mem ..).mpr a]; rfl)
  have sz := byId.partition.1
  simp only [ServiceStage.View.sheet,List.length_map,n,len] at sz
  exact ⟨s,j,x,y,by change w.z.taken ≤ f.a.qty; omega,m,by simp [ServiceStage.View.sheet,n],byId⟩

theorem sound (h : Facts f t w) : StagePrices.Sound f.a w.sheet := by
  obtain ⟨_,_,_,_,_,_,_,q,len,amt,pos⟩ := terms h
  obtain ⟨_,_,_,_,_,m,n,byId⟩ := counted h
  obtain ⟨sz,eq,mem⟩ := byId.partition
  refine ⟨by rw [List.length_append,sz,len],eq.trans amt,?_,n,m,q,?_⟩
  · exact fun p k => pos p (mem p (StagePrices.member _ _ p k))
  · change 0 < f.work.units
    rw [← amt]
    cases e : f.a.prices with
    | nil => simp [e] at len; omega
    | cons p ps =>
      have gt := pos p (by simp [e])
      simp only [total]; omega

end Dogma.Exchange.Batch.StageExchange
