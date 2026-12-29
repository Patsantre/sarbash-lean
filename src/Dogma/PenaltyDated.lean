import Dogma.PenaltyInLieu
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Redress.Release.Penalty.Series
open Nature (Suit alive)
open Forfeit
def periodSize (h : History) (x : Award) := h.observe.day-x.suit.due.day

def afterAssessment (h : History) (x : Award) (xs : List Row) (t : Moment) :=
  (received xs).all fun e =>
    !(e.time.through t && x.fine.direct e) || h.observe.earlier e.time

def afterAll (h : History) (x : Award) (xs : List Row) (t : Moment) :=
  ∀ e∈received xs, e.time.through t=true → Qualifies x.fine e → h.observe.earlier e.time=true

theorem after_iff (h x xs t) : afterAssessment h x xs t=true ↔ afterAll h x xs t := by
  simp only [afterAssessment,afterAll,List.all_eq_true,←direct_iff]
  constructor
  · intro a e i tt u;simpa [tt,u] using a e i
  intro a e i
  cases c : e.time.through t <;> cases d : x.fine.direct e <;> simp
  exact a e i c d

def size (h : History) (w : Choice) (x : Award) (xs : List Row) (t : Moment) :=
  let n := periodSize h x
  h.title.obligation==x.suit.obligation && h.title.cause==Trigger.delay &&
  h.start==x.suit.due.day+1 && decide (0<n) && days h n && h.observe.through t &&
  x.fine==debt h.title x.fine.key x.fine.units && x.fine.key != x.suit.obligation.key &&
  bill h w n==some (10000*x.fine.units) && afterAssessment h x xs t

def Assessed (h : History) (w : Choice) (x : Award) (xs : List Row) (t : Moment) :=
  let n := periodSize h x
  h.title.obligation=x.suit.obligation ∧ h.title.cause=.delay ∧
  h.start=x.suit.due.day+1 ∧ 0<n ∧ days h n=true ∧ h.observe.through t=true ∧
  x.fine=debt h.title x.fine.key x.fine.units ∧ x.fine.key≠x.suit.obligation.key ∧
  bill h w n=some (10000*x.fine.units) ∧ afterAll h x xs t

theorem size_iff (h w x xs t) : size h w x xs t=true ↔ Assessed h w x xs t := by
  simp [size,Assessed,after_iff,and_assoc]

theorem every (h w x xs t) (ok : Assessed h w x xs t) (d : Nat)
    (p : x.suit.due.day<d) (q : d≤h.observe.day) :
    (h.day d).file.breach.debt=x.suit.obligation ∧
    (h.day d).file.breach.event.day=d ∧
    (h.day d).file.breach.event.through h.observe=true ∧
    w d ∈ (Forfeit.status h.view h.strength h.title (h.day d) h.observe).options := by
  obtain ⟨claim,_,k,_,check,_,_,_,amt,_⟩ := ok
  simp only [days,List.all_eq_true,Overdue.Parts.range,beq_iff_eq,periodSize] at check
  have one := check (d-h.start) (by omega)
  rw [Nat.add_sub_of_le (by omega : h.start≤d)] at one
  exact ⟨one.trans claim,((bill_iff ..).mp amt).1 d (by omega) (by unfold periodSize;omega)⟩

def timely (h : History) (e : Row) :=
  e.time.day==h.observe.day || e.time.day==h.observe.day+1





def fromHistory (m : Measure) (h : History) (w : Choice) (x : Award) (xs : List Row)
    (t : Moment) : Option (List Row) := do
  if !size h w x xs t then none else
    let ys ← inspect m x xs t
    if ys.all (timely h) then some ys else none

theorem from_iff (m h w x xs t out) :
    fromHistory m h w x xs t=some out ↔ Assessed h w x xs t ∧ inspect m x xs t=some out ∧
      ∀ e∈out, e.time.day=h.observe.day ∨ e.time.day=h.observe.day+1 := by
  rw [←size_iff]
  cases a : size h w x xs t <;> cases b : inspect m x xs t <;> simp [fromHistory,a,b]
  simp only [timely,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨z,rfl⟩;exact ⟨rfl,z⟩
  rintro ⟨rfl,z⟩;exact ⟨z,rfl⟩

theorem acceptedOrder (xs : List Row) (h : Trace.Admissible xs) :
    Trace.Admissible (received xs) := by
  have j := Trace.ordered_subset h (fun e => e.what.reached)
  unfold received
  generalize xs.filter (fun e => e.what.reached) = ys at j ⊢
  induction j with
  | nil => exact .nil
  | cons e es _ a ih =>
    refine .cons _ _ ih ?_
    intro f m
    obtain ⟨q,k,rfl⟩ := List.mem_map.mp m
    exact a q k
end Dogma.Redress.Release.Penalty.Series
