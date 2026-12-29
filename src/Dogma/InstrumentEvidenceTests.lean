import Dogma.InstrumentEvidence
import Dogma.GuaranteeClosingTests
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6800000
namespace Dogma.Guarantee.End.Accord.Closing.Instrument.Example
open Trial (unbound pay seen atCut)
def first := Ledger.money 41 13 4 8 72
def second (n : Nat) := Ledger.money 42 14 1 8 n
def shown := some seen
def sheet := some {seen with original:=.no}
def account (n : Nat) := pay unbound [first,second n]
def check (n : Nat) := decideEnd .term (account n)
def good (b : Bool) (e : Option Bool) := (some false,e,some b)
theorem pairs :
    check 27 shown=good false (some true) ∧ check 28 shown=good true (some true) ∧
    check 27 sheet=good false (some false) ∧ check 28 sheet=good true (some false) ∧
    check 27 none=good false none ∧ check 28 none=good true none := by
  repeat' first | apply And.intro | rfl
theorem openCases :
    check 27 (some {seen with original:=.unknown})=good false none ∧
    check 27 (some {seen with original:=.conflict})=good false none ∧
    check 28 (some {seen with whenSeen:=⟨15,2⟩})=good true none ∧
    check 28 (some {seen with person:=2})=good true none ∧
    check 29 shown=(some false,some true,none) ∧
    decideEnd .term {account 28 with source:={(account 28).source with marks:=[]}} shown=
      (none,none,none) := by
  repeat' first | apply And.intro | rfl
def atTime (k : Nat) :=
  decideEnd .term (atCut (account 28) 14 k) (some {seen with whenSeen:=⟨14,k⟩})
theorem beforeAfter :
    atTime 0=good false (some true) ∧ atTime 1=good true (some true) := by
  repeat' first | apply And.intro | rfl


theorem impossible :
    ¬∃ f : Option Bool → Option Bool,
      ∀ x : File, Fit .term x →
        f (observe x seen)=(decideEnd .term x shown).2.2 := by
  intro ⟨f,h⟩
  have a : observe (account 27) seen=some true :=
    congrArg (fun z => z.2.1) pairs.1
  have b : observe (account 28) seen=some true :=
    congrArg (fun z => z.2.1) pairs.2.1
  have c : (decideEnd .term (account 27) shown).2.2=some false :=
    congrArg (fun z => z.2.2) pairs.1
  have d : (decideEnd .term (account 28) shown).2.2=some true :=
    congrArg (fun z => z.2.2) pairs.2.1
  have u := h _ ((result ..).mp c).1
  have v := h _ ((result ..).mp d).1
  rw [a,c] at u
  rw [b,d] at v
  exact Bool.false_ne_true (Option.some.inj (u.symm.trans v))
end Dogma.Guarantee.End.Accord.Closing.Instrument.Example
