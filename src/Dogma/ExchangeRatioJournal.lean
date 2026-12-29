import Dogma.ExchangeRatio
import Dogma.LinkedDirection




set_option autoImplicit false
namespace Dogma.ExchangeTime.Ratio
open Linked Linked.Quantity
open Dogma.Exchange.Batch (Totals Entries unpaid)

structure Step where
  day : Nat
  total : Nat
  deriving Repr, DecidableEq


def elapsed (today : Nat) : List Step → Nat
  | [] => 0
  | s::ss => max (if s.day < today then s.total else 0) (elapsed today ss)

def Elapsed (today : Nat) (ss : List Step) (d : Nat) :=
  (d = 0 ∨ ∃ s ∈ ss, s.day < today ∧ s.total = d) ∧
  ∀ s ∈ ss, s.day < today → s.total ≤ d

theorem elapsed_iff (today ss d) : elapsed today ss = d ↔ Elapsed today ss d := by
  have attained (xs : List Step) : Elapsed today xs (elapsed today xs) := by
    induction xs with
    | nil => simp [elapsed,Elapsed]
    | cons s ss ih =>
      rcases ih with ⟨w,u⟩
      simp only [Elapsed,elapsed,List.mem_cons]
      constructor
      · by_cases top : elapsed today ss < (if s.day < today then s.total else 0)
        · rw [Nat.max_eq_left (Nat.le_of_lt top)]
          split at top
          · rename_i h
            exact Or.inr ⟨s,Or.inl rfl,h,by simp [h]⟩
          · omega
        · rw [Nat.max_eq_right (Nat.le_of_not_lt top)]
          rcases w with z|⟨a,m,h,e⟩
          · exact .inl z
          · exact .inr ⟨a,.inr m,h,e⟩
      · rintro x (rfl|m) t
        · rw [if_pos t]; exact Nat.le_max_left ..
        · exact Nat.le_trans (u x m t) (Nat.le_max_right ..)
  have least (a b) (ha : Elapsed today ss a) (hb : Elapsed today ss b) : a ≤ b := by
    rcases ha.1 with rfl|⟨x,m,t,rfl⟩
    · exact Nat.zero_le _
    · exact hb.2 x m t
  exact ⟨fun e => e ▸ attained ss, fun a => Nat.le_antisymm
    (least _ _ (attained ss) a) (least _ _ a (attained ss))⟩

def increasing : List Step → Bool
  | [] => true
  | s::ss => decide (0 < s.total) &&
    ss.all (fun u => decide (s.day < u.day ∧ s.total < u.total)) && increasing ss

inductive Increasing : List Step → Prop
  | nil : Increasing []
  | cons {s ss} (pos : 0 < s.total) (lt : ∀ u ∈ ss, s.day < u.day ∧ s.total < u.total)
      (rest : Increasing ss) : Increasing (s::ss)

theorem increasing_iff (ss) : increasing ss = true ↔ Increasing ss := by
  induction ss with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons s ss ih =>
    simp only [increasing,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,ih]
    constructor
    · exact fun h => .cons h.1.1 h.1.2 h.2
    · intro h
      cases h with
      | cons p l r => exact ⟨⟨p,l⟩,r⟩

structure Input where
  f : Contract
  e : Quality.Event
  reply : Timing.Fixed.Reply
  sites : List Standard.Rule
  clock : CountFrom
  defence : Defence
  terms : Terms
  money : Instalments.Policy
  goods : Instalments.Policy
  voluntary : List Key := []
  earlier : List Step := []
  deriving Repr, DecidableEq

namespace Input

def now (i : Input) := i.e.act.time
def x (i : Input) := snapshot i.f i.now
def price (i : Input) := i.f.x.advance.claim
def lot (i : Input) := i.f.x.principal
def p (i : Input) := i.price.units
def q (i : Input) := i.lot.units
def history (i : Input) := accepted i.f i.e

def days (i : Input) := datesFor i.clock i.x
def agenda (i : Input) := i.earlier ++ i.days.map (fun day => Step.mk day i.p)

theorem deadline_iff (i : Input) (s : Step) :
    s ∈ i.agenda ↔ s ∈ i.earlier ∨ Origin i.clock i.x s.day ∧ s.total = i.p := by
  have append (xs ys : List Step) : s ∈ xs ++ ys ↔ s ∈ xs ∨ s ∈ ys := by
    induction xs with
    | nil => simp
    | cons _ _ ih => simp [ih,or_assoc]
  rw [agenda,append]
  apply or_congr Iff.rfl
  rw [List.mem_map]
  constructor
  · rintro ⟨d,g,rfl⟩
    exact ⟨(origin_iff ..).mp g,rfl⟩
  · rintro ⟨g,h⟩
    exact ⟨s.day,(origin_iff ..).mpr g,by cases s; simp_all⟩

def calendar (i : Input) :=
  increasing i.agenda && i.earlier.all (fun s => decide (s.total < i.p)) &&
    (i.earlier == [] || (i.money.separable && !i.money.together && i.days != []))

def Calendar (i : Input) :=
  Increasing i.agenda ∧ (∀ s ∈ i.earlier, s.total < i.p) ∧
    (i.earlier = [] ∨ (i.money.separable = true ∧ i.money.together = false ∧
      ∃ d, Origin i.clock i.x d))

theorem days_iff (i : Input) : i.days ≠ [] ↔ ∃ d, Origin i.clock i.x d := by
  simp only [← origin_iff,days]
  cases datesFor i.clock i.x <;> simp
  exact ⟨_,Or.inl rfl⟩

theorem calendar_iff (i : Input) : i.calendar = true ↔ i.Calendar := by
  simp [calendar,Calendar,increasing_iff,List.all_eq_true,days_iff,and_assoc]



def entries (i : Input) (b : Bond) (r : Instalments.Policy) :=
  i.history.all fun y =>
    let left := unpaid b i.history y
    !(b.direct y) || Instalments.mustTake r left y ||
      (decide (y.uid ∈ i.voluntary) && Instalments.inside (r.forDebt left) y)

def EntriesOK (i : Input) (b : Bond) (r : Instalments.Policy) :=
  ∀ y ∈ i.history, Qualifies b y →
    let left := unpaid b i.history y
    Instalments.Due r left y ∨
      y.uid ∈ i.voluntary ∧ Instalments.Divisible (r.forDebt left) y

theorem entries_iff (i b r) : entries i b r = true ↔ EntriesOK i b r := by
  simp only [entries,EntriesOK,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true,direct_iff,Instalments.must_iff,decide_eq_true_eq,
    Instalments.inside_iff,or_assoc]
  apply forall_congr'
  intro y
  apply forall_congr'
  intro _
  rw [← direct_iff]
  cases b.direct y <;> simp

def kinds (i : Input) :=
  match i.price.object, i.lot.object with
  | .money _, .thing _ => true
  | _, _ => false

theorem kinds_iff (i : Input) : i.kinds = true ↔
    (∃ currency, i.price.object = .money currency) ∧
    (∃ article, i.lot.object = .thing article) := by
  unfold kinds
  cases i.price.object <;> cases i.lot.object <;> simp

def recorded (i : Input) :=
  admissibleAt i.f i.e i.reply && i.kinds && i.calendar &&
    i.entries i.price i.money && i.entries i.lot i.goods

def Recorded (i : Input) :=
  admissibleAt i.f i.e i.reply = true ∧
  ((∃ currency, i.price.object = .money currency) ∧
   (∃ article, i.lot.object = .thing article)) ∧ i.Calendar ∧
  i.EntriesOK i.price i.money ∧ i.EntriesOK i.lot i.goods

theorem recorded_iff (i : Input) : i.recorded = true ↔ i.Recorded := by
  simp only [recorded,Recorded,Bool.and_eq_true,kinds_iff,calendar_iff,entries_iff,and_assoc]

structure State where
  sums : Totals
  matured : Nat
  deriving Repr, DecidableEq

def count (i : Input) : State :=
  ⟨⟨volume i.lot i.now i.history,received i.x⟩,elapsed i.now.day i.agenda⟩

def read (i : Input) :=
  if i.recorded && decide (i.count.sums.paid ≤ i.p ∧ i.count.sums.taken ≤ i.q)
  then some i.count else none

def Facts (i : Input) (s : State) :=
  i.Recorded ∧ Received i.price i.now i.history s.sums.paid ∧
  Received i.lot i.now i.history s.sums.taken ∧
  Elapsed i.now.day i.agenda s.matured ∧ s.sums.paid ≤ i.p ∧ s.sums.taken ≤ i.q

theorem read_iff (i : Input) (s : State) : i.read = some s ↔ i.Facts s := by
  simp only [read,Facts,← received_iff,← elapsed_iff]
  by_cases h : i.Recorded
  · have m : volume i.price i.now i.history = received i.x := sameMoney _ _ _ h.1
    rw [m]
    cases s with
    | mk sums d =>
      cases sums
      simp only [count,(recorded_iff i).mpr h,Bool.true_and,decide_eq_true_eq,h,true_and]
      split <;> simp_all [and_assoc] <;> omega
  · simp [recorded_iff,h]

theorem matchedSums (i : Input) (s : State) (a : i.read = some s) :
    received i.x = s.sums.paid ∧ remains i.f i.e = i.q - s.sums.taken ∧
    Trace.Admissible i.x.advance.paid ∧ 0 < i.p ∧ 0 < i.q := by
  obtain ⟨⟨j,_⟩,m,k,_⟩ := (read_iff ..).mp a
  have paid := (received_iff ..).mpr m
  have taken := (received_iff ..).mpr k
  have g := sameMoney i.f i.e i.reply j
  simp only [admissibleAt,Bool.and_eq_true] at j
  obtain ⟨_,_,_,_,_,_,_,_,_,q,t,l,_,r⟩ := (admissible ..).mp j.1.1.1.1
  exact ⟨g.symm.trans paid,congrArg (i.q - ·) taken,r,Nat.lt_of_lt_of_le t l,q⟩

theorem bound (i : Input) (s : State) (a : i.read = some s) : s.matured ≤ i.p := by
  obtain ⟨⟨_,_,g,_⟩,_,_,⟨h,_⟩,_⟩ := (read_iff ..).mp a
  rcases h with z | ⟨r,m,_,e⟩
  · omega
  rcases (deadline_iff ..).mp m with m|m
  · have := g.2.1 r m
    omega
  · exact Nat.le_of_eq (e.symm.trans m.2)

theorem fullDate (i : Input) (s : State) (a : i.read = some s) :
    s.matured = i.p ↔ ∃ day, Origin i.clock i.x day ∧ day < i.now.day := by
  obtain ⟨⟨_,_,g,_⟩,_,_,⟨h,u⟩,_⟩ := (read_iff ..).mp a
  have pos := (matchedSums _ _ a).2.2.2.1
  have b := bound _ _ a
  constructor
  · intro e
    rcases h with z|⟨r,m,t,y⟩
    · omega
    rcases (deadline_iff ..).mp m with m|m
    · have := g.2.1 r m
      omega
    · exact ⟨r.day,m.1,t⟩
  · rintro ⟨d,o,t⟩
    exact Nat.le_antisymm b (u ⟨d,i.p⟩ ((deadline_iff ..).mpr (.inr ⟨o,rfl⟩)) t)



def atStep (i : Input) (s : Step) :=
  {i.x with
    agreedLast := some s.day
    advance := {i.x.advance with claim := {i.price with units := s.total}}}

def losses (i : Input) (h : Step → Consequence) :=
  i.agenda.any fun s => damages .independent (i.atStep s) (h s)

theorem losses_iff (i : Input) (h : Step → Consequence) :
    i.losses h = true ↔ ∃ s ∈ i.agenda,
      Connected i.x ∧ Trace.Admissible i.x.advance.paid ∧ s.day < i.now.day ∧
      volume i.price ⟨s.day+1,0⟩ (dueTape i.x s.day) < s.total ∧
      ¬(DefaultTime.Mora (boundary (i.atStep s) s.day) ∧ i.x.advance.noOtherWay = true) ∧
      (h s).answerable = true ∧ (h s).caused = true ∧ 0 < (h s).loss := by
  have same (s : Step) (t : Moment) (xs : Entries) :
      volume (i.atStep s).advance.claim t xs = volume i.price t xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [volume,volume,ih]; rfl
  simp only [losses,List.any_eq_true]
  apply exists_congr
  intro s
  rw [fixedLoss _ _ _ s.day (show (i.atStep s).agreedLast = some s.day from rfl),same]
  rfl

theorem singleLoss (i : Input) (h : Consequence) (one : i.earlier = []) :
    i.losses (fun _ => h) = damages .independent (substituteDate i.clock i.x) h := by
  apply Bool.eq_iff_iff.mpr
  rw [losses_iff,damages_iff]
  simp only [DelayAtLimit,deadline,deadline_iff,one,List.not_mem_nil,false_or,← received_iff]
  constructor
  · rintro ⟨⟨day,k⟩,⟨o,rfl⟩,c,a,t,v,b,r⟩
    exact ⟨c,⟨a,day,o,t,⟨_,rfl,v⟩,b⟩,r⟩
  · rintro ⟨c,⟨a,day,o,t,⟨_,rfl,v⟩,b⟩,r⟩
    exact ⟨⟨day,i.p⟩,⟨o,rfl⟩,c,a,t,v,b,r⟩

end Input
end Dogma.ExchangeTime.Ratio
