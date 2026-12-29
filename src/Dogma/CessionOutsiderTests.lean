import Dogma.CessionOutsider
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 8000
namespace Dogma.Cession.Votes.Outsider.Tests
open Plural.Active
open Cession.Trials (m claim)
open Cession.Votes.Trials (pact offer support)

def r := {claim 100 with terms:=⟨⟨5,2⟩,none,none⟩}
def people : List Person := [3,7,8]
def contract := offer 100
def signatures := support 5 1
def debt := substituteParty r m contract signatures people none
def letter (k : Person) : Letter := ⟨41,17,⟨5,3⟩,⟨7,k,2⟩⟩
def send (k n : Nat) : Wire := ⟨42,17,⟨5,4⟩,⟨7,2,k,.money 1,n⟩⟩
def seen (p : Person) (ls : List Letter) (es : List Wire)
    (u : Plural.Active.Effect := .fixed) (sig := signatures) (s : Option Pact := none) :=
  consult r m contract sig people s u ⟨ls,es⟩ ⟨6,1⟩ p

theorem permissions :
    supported r m contract signatures (.partnership people)=true ∧
    supported r m {contract with willGive:=false} signatures (.partnership people)=false ∧
    supported r m contract (support 5 0) (.partnership people)=false ∧
    debt.map (fun z => z.debt.file.group.holders.ids) = some [6,7,8] ∧
    substituteParty r m contract (support 5 0) people none=none ∧
    substituteParty r m contract (support 5 0) people (some pact)=debt ∧
    substituteParty r m contract [] people (some {pact with names:=.free})=debt ∧
    substituteParty r m {contract with willGive:=false} signatures people none=none ∧
    substituteParty r m {contract with willTake:=false} signatures people none=none ∧
    substituteParty r {m with key:=8} contract signatures people none=none ∧
    substituteParty r {m with next:=2} contract [] people (some {pact with names:=.free})=none ∧
    substituteParty r m contract signatures [3,7,6] none=none := by
  repeat' first | apply And.intro | rfl

theorem oneReceipt :
    seen 6 [letter 6] []=some (.ready 100 true (.only 6)) ∧
    seen 8 [letter 6] []=some (.ready 100 false (.only 6)) ∧
    seen 6 [letter 6] [send 6 100]=some .closed ∧
    seen 7 [letter 6] [send 6 100]=some .closed ∧
    seen 8 [letter 6] [send 6 100]=some .closed ∧
    seen 3 [letter 6] [send 6 100]=none ∧
    seen 7 [letter 6] [send 6 61]=some (.ready 39 false (.only 6)) ∧
    seen 6 [letter 7] [send 6 100]=some (.ready 100 false (.only 7)) ∧
    seen 6 [letter 7] [send 6 100] .acceptance=some .closed ∧
    seen 8 [letter 6] [send 6 100] .fixed (support 5 0)=none ∧
    seen 8 [letter 6] [send 6 100] .fixed (support 5 0) (some pact)=some .closed ∧
    seen 8 [letter 6] [{send 6 100 with uid:=11}]=none ∧
    seen 8 [letter 6] [{send 6 100 with time:=⟨5,0⟩}]=none ∧
    seen 8 [letter 6] [send 3 100]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Votes.Outsider.Tests
