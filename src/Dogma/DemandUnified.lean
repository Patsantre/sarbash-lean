import Dogma.DefaultTime
set_option autoImplicit false
namespace Dogma.DefaultTime.SameNotice
open DemandTime

theorem exclusive (s v t c xs limit) (h : debtorLate s v t c xs=true) :
    insist .still c.claim v t c.cut limit xs=false := by
  obtain ⟨_,⟨m,g,_⟩,_⟩ := (debtor_iff ..).mp h
  exact silence c.claim v t c.cut limit xs (m.day+grace t) ((deadlines_iff ..).mpr ⟨m,g,rfl⟩)

def loanTerms := {blank with loan:=true}
def tally (v : Clock) (t : Terms) (xs : List (Item Call)) (n : Nat)
    (s := Silence.still) :=
  let c := {base with cut:=⟨n,2⟩}
  (deadlines c.claim v t c.cut xs,debtorLate .with405 v t c xs,
    insist s c.claim v t c.cut ⟨4,9⟩ xs)

theorem opposite (v t limit xs y c)
    (h : ask v c t limit xs y=true) :
    deadlines c.claim v t y.time xs=[] := by
  have k := ((ask_iff ..).mp h).2.2.1
  cases m : deadlines c.claim v t y.time xs with
  | nil => rfl
  | cons n ns =>
    have no := silence c.claim v t y.time limit xs n (by rw [m];simp)
    rw [no] at k
    contradiction

theorem unreceived :
    let a := [sent 1 1 10 none]
    let b := {loanTerms with different:=some (.terms,5)}
    ask .presentation noOrder b ⟨4,9⟩ a notice=false ∧
    ask .receipt noOrder b ⟨4,9⟩ a notice=true ∧
    ask .receipt noOrder loanTerms ⟨4,9⟩ a notice=false ∧
    afterRequest .receipt true noOrder notice b ⟨4,9⟩ a=true ∧
    afterRequest .receipt true unable notice b ⟨4,9⟩ a=false ∧
    afterRequest .presentation true noOrder notice b ⟨4,9⟩ a=false := by decide

theorem initiated :
    let a := [sent 1 1 10 none]
    let b := {loanTerms with different:=some (.terms,5)}
    tally .receipt loanTerms a 31=([31],false,false) ∧
    tally .receipt loanTerms a 35=([31],true,false) ∧
    tally .presentation loanTerms a 35=([31],true,false) ∧
    tally .receipt b a 35=([],false,true) ∧
    tally .receipt b pair 35=([8],true,false) ∧
    tally .receipt loanTerms [sent 1 1 11 none] 35=([],false,true) ∧
    tally .receipt loanTerms [sent 1 6 10 none] 37=([36],true,false) ∧
    tally .receipt loanTerms [sent 1 6 10 none] 37 .withinReasonable=([36],true,true) := by
  intro a b
  repeat' first | apply And.intro | rfl
end Dogma.DefaultTime.SameNotice
