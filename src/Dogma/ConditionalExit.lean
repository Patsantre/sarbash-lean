import Dogma.Conditions
set_option autoImplicit false
namespace Dogma.Conditions
open Unilateral

structure Use where
  q : Question
  since : Moment
  lag : Nat
  notices : List (Item Notice)
  deriving Repr, DecidableEq

def PowerAgreement (q : Question) := Unilateral.Power .notAll q .agreement

def exitBy (a : Use) (prerequisite : Moment → Bool) (cut : Moment) :=
  a.q.act == .leave && a.q.c.first.id != a.q.c.second.id &&
    decide (.agreement ∈ grounds .notAll a.q) &&
    a.notices.any (fun e =>
      e.deal == a.q.c.deal && e.what == required a.q && a.since.through e.time &&
      prerequisite e.time && (!a.q.prior || e.time.earlier cut) && (matures e.time a.lag).through cut)

theorem exit_iff (a : Use) (test : Moment → Bool) (t : Moment) :
    exitBy a test t = true ↔ a.q.act = .leave ∧ a.q.c.first.id ≠ a.q.c.second.id ∧
     PowerAgreement a.q ∧
     ∃ e ∈ a.notices, e.deal = a.q.c.deal ∧ e.what = required a.q ∧ a.since.through e.time = true ∧
       test e.time = true ∧ (a.q.prior=false ∨ e.time.earlier t=true) ∧
       (matures e.time a.lag).through t = true := by
  simp [exitBy,List.any_eq_true,grounds_iff,and_assoc,PowerAgreement]

def separate (xs : List (Item Incident)) (ys : List (Item Notice)) :=
  xs.all (fun x => ys.all (fun y => x.uid != y.uid && x.time != y.time))

theorem separate_iff (xs ys) : separate xs ys = true ↔
    ∀ x ∈ xs, ∀ y ∈ ys, x.uid ≠ y.uid ∧ x.time ≠ y.time := by
  simp [separate,List.all_eq_true]

def competition (a : Use) (contest : Key) (entries : List (Item Incident)) (t : Moment) :=
  Trace.ordered (through entries t) && Trace.ordered (through a.notices t) &&
  separate (through entries t) (through a.notices t) &&
  exitBy a (fun r => entries.any (fun x => x.deal == a.q.c.deal &&
    x.what == .win a.q.c.first.id contest && a.since.through x.time && x.time.earlier r)) t

theorem competition_iff (a : Use) (contest : Key) (entries : List (Item Incident)) (t : Moment) :
    competition a contest entries t = true ↔ Trace.Admissible (through entries t) ∧
     Trace.Admissible (through a.notices t) ∧
     (∀ x ∈ through entries t, ∀ y ∈ through a.notices t, x.uid ≠ y.uid ∧ x.time ≠ y.time) ∧
     a.q.act = .leave ∧ a.q.c.first.id ≠ a.q.c.second.id ∧ PowerAgreement a.q ∧
     ∃ e ∈ a.notices, e.deal = a.q.c.deal ∧ e.what = required a.q ∧ a.since.through e.time = true ∧
       (∃ x ∈ entries, x.deal = a.q.c.deal ∧ x.what = .win a.q.c.first.id contest ∧
         a.since.through x.time = true ∧ x.time.earlier e.time = true) ∧
       (a.q.prior=false ∨ e.time.earlier t=true) ∧ (matures e.time a.lag).through t = true := by
  simp [competition,exit_iff,separate_iff,Trace.ordered_iff,List.any_eq_true,and_assoc]

def ahead (a : Use) (reasonable : Bool) (t : Moment) :=
  reasonable && Trace.ordered (through a.notices t) && exitBy a (fun r => r.earlier t) t

theorem ahead_iff (a : Use) (reasonable : Bool) (t : Moment) :
    ahead a reasonable t = true ↔ reasonable = true ∧ Trace.Admissible (through a.notices t) ∧
     a.q.act = .leave ∧ a.q.c.first.id ≠ a.q.c.second.id ∧ PowerAgreement a.q ∧
     ∃ e ∈ a.notices, e.deal = a.q.c.deal ∧ e.what = required a.q ∧ a.since.through e.time = true ∧
       e.time.earlier t = true ∧ (matures e.time a.lag).through t = true := by
  have same (u g : Prop) : u ∧ (a.q.prior=false ∨ u) ∧ g ↔ u ∧ g :=
    ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,Or.inr h.1,h.2⟩⟩
  simp [ahead,exit_iff,Trace.ordered_iff,and_assoc,same]

theorem uses (a reasonable t) (h : ahead a reasonable t = true) :
    exercise .notAll a.q a.notices a.lag reasonable t = true := by
  obtain ⟨g,_,_,_,p,e,ε,d,w,_,early,u⟩ := (ahead_iff ..).mp h
  exact (exercise_iff ..).mpr ⟨⟨.agreement,p⟩,g,e,ε,d,w,Or.inr early,u⟩

def period (q : Question) (since delivery : Moment) (wait : Nat) (reasonable : Bool) (periodKey : Nat)
    (notices : List (Key × Item Notice)) :=
  reasonable && Trace.ordered (through (notices.map Prod.snd) delivery) &&
  exitBy ⟨q,since,wait,(notices.filter (fun x => x.1 == periodKey)).map Prod.snd⟩
    (fun r => r.earlier delivery) delivery

theorem specific (q : Question) (since t : Moment) (wait : Nat) (reasonable : Bool) (periodKey : Nat)
    (notices : List (Key × Item Notice)) :
    period q since t wait reasonable periodKey notices = true ↔ reasonable = true ∧
      Trace.Admissible (through (notices.map Prod.snd) t) ∧
      q.act = .leave ∧ q.c.first.id ≠ q.c.second.id ∧ PowerAgreement q ∧
      ∃ x ∈ notices, x.1 = periodKey ∧ x.2.deal = q.c.deal ∧ x.2.what = required q ∧
        since.through x.2.time = true ∧ x.2.time.earlier t = true ∧ (matures x.2.time wait).through t = true := by
  simp only [period,Bool.and_eq_true,Trace.ordered_iff,exit_iff,List.mem_map,List.mem_filter,
    beq_iff_eq,and_assoc]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' ?_))))
  constructor
  · rintro ⟨a,⟨b,h,z,rfl⟩,r,s,p,g,_,u⟩
    exact ⟨b,h,z,r,s,p,g,u⟩
  · rintro ⟨b,h,z,r,s,p,g,u⟩
    exact ⟨b.2,⟨b,h,z,rfl⟩,r,s,p,g,Or.inr g,u⟩

namespace Trials
def leaseFile (business enabled : Bool) (received : Nat) : Use :=
  ⟨contract true business true enabled,⟨1,0⟩,2,
    if received = 0 then [] else [{sent with time:=⟨received,1⟩}]⟩
def ends (business enabled : Bool) (received cut : Nat) :=
  ahead (leaseFile business enabled received) true ⟨cut,0⟩
def victory (d : Nat) (who := 10) : Item Incident := ⟨8,7,⟨d,0⟩,.win who 77⟩

theorem lease_cases :
    ends false false 5 7 = false ∧ ends false true 5 7 = true ∧
    ends true false 5 7 = true ∧ ends false true 5 6 = false ∧
    ends false true 0 7 = false ∧
    competition (leaseFile true false 5) 77 [victory 4] ⟨7,0⟩ = true ∧
    competition (leaseFile true false 5) 77 [] ⟨7,0⟩ = false ∧
    competition (leaseFile true false 5) 77 [victory 6] ⟨7,0⟩ = false ∧
    competition (leaseFile true false 5) 77 [victory 4 20] ⟨7,0⟩ = false ∧
    competition (leaseFile true false 0) 77 [victory 4] ⟨7,0⟩ = false := by decide

theorem particular :
    period lease ⟨1,0⟩ ⟨7,0⟩ 2 true 3 [(3,sent)] = true ∧
    period lease ⟨1,0⟩ ⟨7,0⟩ 2 true 4 [(3,sent)] = false ∧
    period lease ⟨1,0⟩ ⟨6,5⟩ 2 true 3 [(3,sent)] = false ∧
    period lease ⟨1,0⟩ sent.time 0 true 3 [(3,sent)] = false ∧
    period lease ⟨1,0⟩ ⟨5,2⟩ 0 true 3 [(3,sent)] = true ∧
    period lease ⟨6,0⟩ ⟨7,0⟩ 2 true 3 [(3,sent)] = false ∧
    period lease ⟨1,0⟩ ⟨7,0⟩ 2 false 3 [(3,sent)] = false ∧
    period lease ⟨1,0⟩ ⟨7,0⟩ 2 true 3 [(3,sent),(4,sent)] = false ∧
    ahead (leaseFile true false 5) false ⟨7,0⟩ = false ∧
    ahead ⟨lease,⟨1,0⟩,0,[sent]⟩ true sent.time = false ∧
    ahead ⟨lease,⟨1,0⟩,0,[sent]⟩ true ⟨5,2⟩ = true := by decide

theorem afterWin :
    competition (leaseFile true false 5) 77 [{victory 4 with uid:=9}] ⟨7,0⟩ = false ∧
    competition (leaseFile true false 5) 77 [{victory 4 with time:=sent.time}] ⟨7,0⟩ = false ∧
    competition (leaseFile true false 5) 77 [victory 5] ⟨7,0⟩ = true ∧
    competition (leaseFile true false 5) 77 [victory 5,victory 8] ⟨7,0⟩ = true ∧
    competition (leaseFile true false 5) 77 [victory 5,victory 8] ⟨8,0⟩ = false := by decide

end Trials
end Dogma.Conditions
