import Dogma.ConformJoint
set_option autoImplicit false
namespace Dogma.Standard.Conform.Joint.Tests
open Quality (Event truck)
open Dogma.Standard.Conform.Tests
def start (k : Nat) := question .missing fun _ => [earliest k]
def both (k : Nat) := question .missing fun n => earliest k :: instant n

theorem position (f : Nat → List (Demand Event)) (es e)
    (h : grade .jointly (question .missing f) es e=.yes) :
    Fits .jointly (f 2) e := by
  obtain ⟨t,r,u,w⟩ := (proper ..).mp h
  change Priority.Disposition.consider (.reached .obligation (.resolved ⟨309,2⟩))=
    .consider (.reached t (.resolved r)) at u
  cases u; exact w

theorem separate (es : List Event) (a) :
    strong .jointly [whenDue,start 3] es a≠.no := by
  apply noWitness
  intro b _ ok
  exact impossible b ⟨position instant es b (ok _ (List.mem_cons_self ..)),
    position (fun _ => [earliest 3]) es b (ok _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))⟩

theorem joined (es : List Event) (a) :
    strong .jointly [both 3] es a≠.no := by
  apply noWitness
  intro b _ ok
  have u := (exact ..).mpr (position (fun n => earliest 3 :: instant n) es b (ok _ (List.mem_cons_self ..)))
  have first : 3≤b.act.time.pos := of_decide_eq_true (obligatory _ _ _ (earliest 3)
    (List.mem_cons_self ..) rfl u)
  have last : b.act.time.pos≤2 := of_decide_eq_true (obligatory _ _ _
    ⟨.law,fun e : Event => decide (e.act.time.pos≤2)⟩
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) rfl u)
  omega

theorem contrast :
    assess .jointly [whenDue,start 3] shown (truck 3 true)=.no ∧
    assess .jointly [both 3] shown (truck 3 true)=.unknown ∧
    strong .jointly [whenDue,start 3] shown (truck 3 true)=.unknown ∧
    strong .jointly [both 3] shown (truck 3 true)=.unknown ∧
    strong .jointly [whenDue,start 2] shown (truck 3 true)=.no ∧
    strong .jointly [both 2] shown (truck 3 true)=.no ∧
    strong .jointly [whenDue,start 2] [truck 1 true,truck 3 true] (truck 3 true)=.unknown ∧
    strong .jointly [whenDue,start 2] [] (truck 2 true)=.yes ∧
    strong .jointly [ambiguous,whenDue] shown (truck 3 true)=.unknown := by
  repeat' first | apply And.intro | rfl
end Dogma.Standard.Conform.Joint.Tests
