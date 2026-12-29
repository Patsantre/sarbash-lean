import Dogma.AstreintePortionBridge



set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act.Method
open Preserve (Matter)
open Cut (Entry Reading past)
open Portion (Terms Status)



def item (m : Matter) (r : Record) :=
  m.given.orElse (fun _ => r.delivered.map Receipt.e)

def joined (m : Matter) (r : Record) := {m with given := item m r}

def channels (m : Matter) (r : Record) :=
  (Foreign.money m.i.debt.object && m.given == none && r.delivered == none) ||
  (tangible m.i.debt.object &&
    r.delivered.all (fun y => item m r == some y.e))

def Channels (m : Matter) (r : Record) :=
  ((∃ k, m.i.debt.object = .money k) ∧ m.given = none ∧ r.delivered = none) ∨
  (tangible m.i.debt.object = true ∧ ∀ y, r.delivered = some y → item m r = some y.e)

theorem channels_iff (m r) : channels m r = true ↔ Channels m r := by
  cases h : r.delivered <;> simp [channels,Channels,h,Foreign.money_iff,Option.all,and_assoc]




def evidence (p : Terms) (m : Matter) (r : Record) : Terms :=
  if tangible m.i.debt.object then {p with mode := fun _ => r.delivered.map Receipt.mode}
  else p

def sheet (m : Matter) (r : Record) : Matter :=
  {m with cash := if tangible m.i.debt.object then (item m r).toList else m.cash}

def allowedRow (p : Terms) (r : Record) (e : Entry) :=
  r.x.case.date.earlier e.time && e.uid != r.x.case.number &&
    (p.mode e != some .enforced || Portion.canCollect p r e.time)

def AllowedRow (p : Terms) (r : Record) (e : Entry) :=
  r.x.case.date.earlier e.time = true ∧ e.uid ≠ r.x.case.number ∧
    (p.mode e = some .enforced → Portion.Collection p r e.time)

theorem row_iff (p r e) : allowedRow p r e = true ↔ AllowedRow p r e := by
  by_cases h : p.mode e = some .enforced <;>
    simp [allowedRow,AllowedRow,Portion.collection_iff,h,and_assoc]


def acceptsBook (w : Reading) (p : Terms) (m : Matter) (r : Record) :=
  channels m r && Preserve.admissible (joined m r) &&
  Cut.connects (joined m r) r.x.case.suit r.x.case.date && Cut.ready w r m.t &&
  r.x.case.suit.closed == none && r.x.case.suit.completed == none &&
  r.forceAfter.all (finalAt r) &&
  (sheet m r).cash.all (fun e => !m.i.debt.direct e || allowedRow (evidence p m r) r e) &&
  decide (volume m.i.debt m.t (sheet m r).cash ≤ m.i.debt.units)

structure Valid (w : Reading) (p : Terms) (m : Matter) (r : Record) : Prop where
  channel : Channels m r
  original : Preserve.Original (joined m r)
  link : Cut.Linked (joined m r) r.x.case.suit r.x.case.date
  court : Cut.Ready w r m.t
  live : r.x.case.suit.closed = none
  actual : r.x.case.suit.completed = none
  grace : ∀ g, r.forceAfter = some g → ∃ d, r.effective = some d ∧ d.through g = true
  entries : ∀ e ∈ (sheet m r).cash, Qualifies m.i.debt e → AllowedRow (evidence p m r) r e
  bound : volume m.i.debt m.t (sheet m r).cash ≤ m.i.debt.units

theorem valid_iff (w p m r) : acceptsBook w p m r = true ↔ Valid w p m r := by
  have imp (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by cases x <;> simp
  have grace : r.forceAfter.all (finalAt r) = true ↔
      ∀ g, r.forceAfter = some g → ∃ d, r.effective = some d ∧ d.through g = true := by
    cases r.forceAfter <;> simp [Option.all,finality]
  simp only [acceptsBook,Bool.and_eq_true,channels_iff,Preserve.original,Cut.linked,
    Cut.valid,beq_iff_eq,grace,List.all_eq_true,imp,direct_iff,row_iff,decide_eq_true_eq,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h,i⟩ => ⟨a,b,c,d,e,f,g,h,i⟩,
    fun ⟨a,b,c,d,e,f,g,h,i⟩ => ⟨a,b,c,d,e,f,g,h,i⟩⟩

theorem Valid.positive {w p m r} (v : Valid w p m r) : 0 < m.i.debt.units := by
  have k : r.x.case.suit.obligation = m.i.debt := v.link.1
  rw [← k]
  exact v.court.1.1.1.2.2.1

theorem Valid.ordered {w p m r} (v : Valid w p m r) : Trace.Admissible (sheet m r).cash := by
  unfold sheet
  cases tangible m.i.debt.object with
  | false => exact v.original.2.2.2.1
  | true =>
    simp only [if_true]
    cases item m r with
    | none => exact .nil
    | some e => exact .cons e [] .nil (by simp)


theorem item_seen (m r e) : item (past m) (Cut.view r m.t) = some e ↔
    ((m.given = some e ∧ e.time.through m.t = true) ∨
     ((past m).given = none ∧ ∃ y, r.delivered = some y ∧
       y.e.time.through m.t = true ∧ y.e = e)) := by
  rw [← Cut.seenGiven]
  have d : ∀ y, (Cut.view r m.t).delivered = some y ↔
      r.delivered = some y ∧ y.e.time.through m.t = true := fun _ => Cut.filtered ..
  unfold item
  have mapped (o : Option Receipt) : o.map Receipt.e = some e ↔ ∃ y, o = some y ∧ y.e = e := by
    cases o <;> simp
  cases (past m).given <;> simp [Option.orElse,mapped,d,and_assoc]

theorem visible (m r) : ∀ e ∈ (sheet (past m) (Cut.view r m.t)).cash,
    e.time.through m.t = true := by
  intro e i
  simp only [sheet] at i
  split at i
  · have hit : item (past m) (Cut.view r m.t) = some e := (Cut.member ..).mp i
    rcases (item_seen ..).mp hit with ⟨_,k⟩|⟨_,y,_,k,rfl⟩ <;> exact k
  · exact ((Cut.seenCash ..).mp i).2

def unknownRows (p : Terms) (xs : Cash) := xs.filter fun e => (p.mode e).isNone

structure Report where
  answer : Portion.Answer
  unknown : Nat
  deriving Repr, DecidableEq

def audit (w : Reading) (p : Terms) (m : Matter) (r : Record) : Option Report :=
  if acceptsBook w p m r then
    let a := sheet m r
    let k := evidence p m r
    let s := Portion.status k a r
    let c := Portion.clock r s.capped
    (Cut.bill c m.t m.cash).map fun z =>
      ⟨⟨s, Cut.accrued c m.t, z⟩, volume m.i.debt m.t (unknownRows k a.cash)⟩
  else none

def run (w : Reading) (p : Terms) (m : Matter) (r : Record) :=
  audit w p (past m) (Cut.view r m.t)



def ReadingAt (w : Reading) (p : Terms) (m : Matter) (r : Record) (z : Report) :=
  let c := Portion.clock r z.answer.main.capped
  Valid w p m r ∧
  Portion.Describes (evidence p m r) (sheet m r) r z.answer.main ∧
  (∃ u, Cut.Boundary c m.t u ∧ ∃ n, OpenDays (Cut.plain c) u n ∧ c.award*n = z.answer.accrued) ∧
  Cut.Bill c m.t m.cash z.answer.fee ∧
  Received m.i.debt m.t (unknownRows (evidence p m r) (sheet m r).cash) z.unknown

theorem crossing (m : Matter) (n : Nat) (d : Option Moment)
    (ord : Trace.Admissible m.cash) (vis : ∀ e ∈ m.cash, e.time.through m.t = true)
    (pos : 0 < n) :
    Portion.cross m.i.debt n m.cash = d ↔ Portion.AtVolume m.i.debt m n d := by
  cases d with
  | some u => exact Portion.first_iff _ _ _ _ ord pos
  | none =>
    have same : m.cash.filter (fun e => e.time.through m.t) = m.cash := by
      generalize m.cash = xs at vis ⊢
      induction xs with
      | nil => rfl
      | cons e xs ih =>
        simp [List.filter,vis e (List.mem_cons_self ..),ih (fun y i => vis y (List.mem_cons_of_mem _ i))]
    have no := Portion.unfinished m.i.debt m.cash n m.t (by rw [same]; exact ord) pos
    rw [same] at no
    simpa only [Portion.AtVolume,←received_iff,exists_eq_left'] using no

theorem description (p : Terms) (m : Matter) (r : Record) (s : Status)
    (ord : Trace.Admissible m.cash) (vis : ∀ e ∈ m.cash, e.time.through m.t = true)
    (pos : 0 < m.i.debt.units) :
    Portion.status p m r = s ↔ Portion.Describes p m r s := by
  have goalPos : 0 < Portion.target p m.i.debt := by cases h : p.basis <;> simp [Portion.target,h,pos]
  have bb (x y : Bool) : (y = true ↔ x = true) ↔ x = y := by cases x <;> cases y <;> simp
  have small : Portion.Short m.i.debt m ↔ decide (volume m.i.debt m.t m.cash < m.i.debt.units) = true := by
    simp [Portion.Short,←received_iff]
  cases s
  simp only [Portion.status,Status.mk.injEq,Portion.Describes,Dogma.balance,←settle_iff,exists_eq_left',
    ←crossing m _ _ ord vis pos,←crossing m _ _ ord vis goalPos,
    small,←received_iff,←finality,←Portion.collection_iff,←Bool.and_eq_true,bb]

theorem result (w p m r z) :
    run w p m r = some z ↔ ReadingAt w p (past m) (Cut.view r m.t) z := by
  obtain ⟨⟨s,n,b⟩,u⟩ := z
  by_cases h : Valid w p (past m) (Cut.view r m.t)
  · simp only [run,audit,if_pos ((valid_iff ..).mpr h),ReadingAt,h,true_and,
      ←description _ _ _ _ h.ordered (visible m r) h.positive,←Cut.formula,←Cut.account,
      ←received_iff]
    generalize Portion.status _ _ _ = a
    constructor
    · intro ok
      cases k : Cut.bill (Portion.clock (Cut.view r m.t) a.capped) (past m).t (past m).cash <;>
        simp only [k,Option.map,Option.some.injEq,Report.mk.injEq,Portion.Answer.mk.injEq] at ok
      rcases ok with ⟨⟨rfl,rfl,rfl⟩,rfl⟩
      exact ⟨rfl,rfl,k,rfl⟩
    · rintro ⟨rfl,rfl,k,rfl⟩
      rw [k]
      rfl
  · simp [run,audit,valid_iff,h,ReadingAt]

theorem future (w p m r xs) (h : ∀ e ∈ xs, m.t.earlier e.time = true) :
    run w p {m with cash := m.cash ++ xs} r = run w p m r := by
  simp only [run,Cut.unseen _ _ h]

end Dogma.Redress.Nature.Choice.Act.Method
