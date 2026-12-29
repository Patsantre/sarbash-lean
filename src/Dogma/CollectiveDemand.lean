import Dogma.ActiveExamples
set_option autoImplicit false
namespace Dogma.Plural.Active.Common



structure Joint where
  letter : Letter
  signers : List Person
  deriving Repr, DecidableEq

def asSigner (j : Joint) (k : Person) : Letter :=
  {j.letter with what:={j.letter.what with creditor:=k}}

def together (a : FileAt) (d : Person) (cut : Moment) (j : Joint) :=
  Many.distinct j.signers && decide (j.letter.what.creditor ∈ j.signers) &&
    a.debt.file.group.holders.ids.all (fun k => decide (k ∈ j.signers)) &&
    j.signers.all (fun k => live a d cut (asSigner j k))

theorem together_iff (a d cut j) : together a d cut j=true ↔
    Many.Distinct j.signers ∧ j.letter.what.creditor ∈ j.signers ∧
    (∀ k ∈ a.debt.file.group.holders.ids, k ∈ j.signers) ∧
    (∀ k ∈ j.signers, live a d cut (asSigner j k)=true) := by
  simp [together,List.all_eq_true,Many.distinct_iff,and_assoc]

theorem exactSet (a d cut j) (h : together a d cut j=true) (k) :
    k ∈ j.signers ↔ k ∈ a.debt.file.group.holders.ids := by
  obtain ⟨_,_,includeAll,signed⟩ := (together_iff ..).mp h
  refine ⟨fun hk => ?_,includeAll k⟩
  obtain ⟨_,_,_,⟨n,ok,_⟩,_⟩ := (live_iff ..).mp (signed k hk)
  exact ((assigned ..).mp ok).2.2.1

theorem each (a d cut j) (h : together a d cut j=true) :
    live a d cut j.letter=true := by
  obtain ⟨_,mem,_,all⟩ := (together_iff ..).mp h
  exact all _ mem


def pay (a : FileAt) (j : Joint) (w : Wire) (t : Moment) :=
  if together a (debtor a) w.time j && w.time.through t && w.what.recipient==j.letter.what.creditor
    then evaluate .fixed .all a ⟨[j.letter],[w]⟩ t
    else none

theorem paid_iff (a j w t z) : pay a j w t=some z ↔
    together a (debtor a) w.time j=true ∧ w.time.through t=true ∧
    w.what.recipient=j.letter.what.creditor ∧
    evaluate .fixed .all a ⟨[j.letter],[w]⟩ t=some z := by
  unfold pay
  split <;> simp_all [and_assoc]

namespace Examples
open Trials
def ask (xs : List Person) := Joint.mk (ask20 4) xs
def outcome (xs : List Person) (n : Nat) (r := 20) :=
  (pay base (ask xs) (wire 3 r n 10 5) (day 10)).map Passive.Book.due
theorem possible :
    outcome [20,21] 100=some 0 ∧ outcome [21,20] 100=some 0 ∧
    outcome [20,21] 40=some 60 ∧ outcome [20,21] 40 21=none ∧
    outcome [20,20] 100=none ∧ outcome [20,21,22] 100=none ∧
    outcome [20] 100=none ∧ Trials.due .fixed [ask20 4] 20 100=some 0 := by
  decide

theorem delayOne :
    let a := {base with extensions:=[extension [21]]}
    let cut : Moment := ⟨10,5⟩
    live a 10 cut (ask20 4)=true ∧ together a 10 cut (ask [20,21])=false ∧
    together base 10 cut (ask [20,21])=true ∧
    together base 10 ⟨10,4⟩ (ask [20,21])=false := by
  decide
end Examples
end Dogma.Plural.Active.Common
