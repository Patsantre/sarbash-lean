import Dogma.WholeConsent
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 39000
namespace Dogma.Whole.Package.Example
open Whole.Tests (paid transfer divided pairOnly old k fresh t ref)
open Assumption.Defence (Time)
def r : Line := ⟨"цена",old,k,"рубль",100,true,.ordinary⟩
def w : Line := ⟨"работы",k,old,"секция",10,false,.ordinary⟩
def document : Paper := ⟨ref,[w,r],.yes⟩
def result (c : Contract) (p:=document) (d:=t 20) : Option (Time × Nat × Nat) := do
  let (h,s) ← complete c p d (t 24)
  let [a] := s.credits | none
  let [b] := s.duties | none
  return (h,a.remaining,b.remaining)
def consent (d:=t 11) :=
  {pairOnly with facts:={pairOnly.facts with messages:=[pairOnly.agreement.directConsent d]}}
def admitted (d : Time) (rev:="4") :=
  let c := consent
  let extra : List (Obligations.DebtAssumption.Assent String String) :=
    [⟨{ref with version:=rev},k,d⟩]
  {c with facts:={c.facts with assents:=c.facts.assents++extra}}

theorem customer :
    result (transfer 100 true)=some (t 10,100,10) ∧
    result (transfer 100 true) document ⟨10,11⟩=none ∧
    result (transfer 100 false)=none ∧ result pairOnly=none ∧
    result consent=some (t 11,100,10) ∧
    result consent document ⟨11,11⟩=none ∧ result consent document (t 11)=some (t 11,100,10) ∧
    result (admitted (t 18))=none ∧ result (admitted (t 20))=none ∧
    result (admitted ⟨20,13⟩)=some (t 11,100,10) ∧
    result (admitted (t 20) "5")=some (t 11,100,10) ∧
    result (paid 1)=some (t 10,70,6) := by
  repeat' first | apply And.intro | rfl

def fewer (ls : List Line) := result (paid 1) {document with lines:=ls}
def state (c : Contract) (p:=document) :=
  (review c p (t 20) (t 24)).map fun a => (a.decision.moves "цена",a.decision.moves "работы")

theorem inventory :
    fewer [r]=none ∧ fewer [w]=none ∧ fewer [r,r]=none ∧ fewer [w,r,r]=none ∧
    fewer [w,{r with unitCount:=70}]=none ∧ fewer [{w with item:="метр"},r]=none ∧
    fewer [w,r,{r with id:="поставка"}]=none ∧
    fewer [r,w]=some (t 10,70,6) ∧
    result (paid 1) {document with verified:=.unknown}=none ∧
    result (paid 1) {document with about:={ref with incoming:="Ф"}}=none ∧
    state pairOnly=some (false,false) ∧ state (paid 1)=some (true,true) := by
  repeat' first | apply And.intro | rfl

def bigger := {document with lines:=[{r with unitCount:=10000},w]}
theorem severed :
    state (divided 1 1) bigger=some (true,false) ∧
    state (divided 2 1) bigger=some (false,true) ∧
    state (divided 1 0) bigger=some (false,false) ∧
    result (divided 1 1) bigger=none ∧ result (divided 2 1) bigger=none ∧
    result (divided 0 0) bigger=some (t 10,7000,6) := by
  repeat' first | apply And.intro | rfl
end Dogma.Whole.Package.Example
