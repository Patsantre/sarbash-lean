import Dogma.BeforeOrderClaims
import Dogma.PartialDefenceTests
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 700000

namespace Dogma.Foreign.PartialDefence.Before.Tests
open Actor PersonalOffer


def debt : Bond := ⟨7,7,5,.agreement,10,20,.doAct,.money 1,100⟩
def offer : Item Delivery := ⟨8,7,⟨5,1⟩,⟨7,30,20,.money 1,41⟩⟩
def direction : Item Order := ⟨6,7,⟨4,2⟩,⟨10,30,20,7,18,9,false,true⟩⟩
def portion (n : Nat) : Instalments.Piece := ⟨.terms,7,some 5,some n⟩
def base : Tender := {frame := ⟨debt,offer,[],[]⟩, due := ⟨5,1⟩, partRules := [portion 41]}
def put (d : Item Order) : Tender := {base with frame := {base.frame with directions := [d]}}
def onOrder := put direction
def danger : Threat := ⟨30,10,7,91,91,true,true,debt,offer⟩
def onRisk := {base with threats := [danger]}
def info (r : Reason) (m : Moment := ⟨5,1⟩) : Notice := ⟨20,debt,offer,m,r⟩
def reaction (c : Choice) : Item Response := ⟨12,7,⟨5,3⟩,⟨20,30,debt,8,c⟩⟩
def dossier (t : Tender) (r : Reason) (c : Choice) : File :=
  {t := t,cut := ⟨5,4⟩,news := [info r],answers := [reaction c]}
def byOrder := dossier onOrder .order .accept
def byRisk := dossier onRisk .loss .accept
def pact41 : Item Pact :=
  ⟨63,19,⟨3,1⟩,⟨30,20,.money 1,41,⟨30,20,[],63,[⟨30,63⟩,⟨20,63⟩]⟩⟩⟩
def plus (f : File) (p : Item Pact := pact41) := {f with contract := some p}
def ask (who n : Nat) : Demand := ⟨20,who,.doAct,.money 1,n⟩

def order : Entry := ⟨direction.uid,direction.deal,direction.time,.assignment direction.what⟩
def risk : Entry := ⟨6,7,⟨4,2⟩,.danger 30 10 debt 91 91 true true⟩
def want : Entry := ⟨6,7,⟨4,2⟩,.initiative 30 debt⟩

def book (e : Entry) (t : Moment := ⟨5,0⟩) (news : Moment := ⟨4,3⟩) (reader : Person := 20) : Ledger :=
  ⟨debt,30,t,[e],[⟨reader,e,news⟩],none⟩
def extra (a : Ledger) (p := pact41) := {a with contract := some p}
def atCut (a : Ledger) (o : Option File := none) :=
  (read .listed a o).map fun z => (z.grounds,z.learned,z.demands,z.receipt.isSome)

theorem prior :
    atCut (book order) = some ([order],[order],[ask 10 100],false) ∧
    atCut (book order) (some byOrder) = atCut (book order) ∧
    atCut (book order ⟨4,1⟩) = some ([],[],[ask 10 100],false) ∧
    atCut (book order ⟨4,2⟩) = some ([order],[],[ask 10 100],false) ∧
    atCut (book order ⟨5,0⟩ ⟨4,1⟩) = some ([order],[],[ask 10 100],false) ∧
    atCut (book order ⟨5,0⟩ ⟨4,3⟩ 10) = some ([order],[],[ask 10 100],false) ∧
    atCut (book order ⟨5,0⟩ ⟨5,1⟩) = some ([order],[],[ask 10 100],false) ∧
    atCut (extra (book order)) = some ([order],[order],[ask 10 100,ask 30 41],false) := by
  repeat' first | apply And.intro | rfl

theorem initiative :
    atCut (book want) = some ([want],[want],[ask 10 100],false) ∧
    atCut (book risk) = some ([risk],[risk],[ask 10 100],false) ∧
    atCut (book {risk with what:=.danger 30 10 debt 91 92 true true}) =
      some ([],[],[ask 10 100],false) ∧
    atCut (extra (book risk)) = some ([risk],[risk],[ask 10 100,ask 30 41],false) ∧
    atCut (extra (book order) {pact41 with deal:=18}) = atCut (book order) ∧
    atCut (extra (book order) {pact41 with time:=⟨5,1⟩}) = atCut (book order) ∧
    atCut (extra (book order) {pact41 with what:={pact41.what with client:=10}}) =
      atCut (book order) := by
  repeat' first | apply And.intro | rfl

theorem whenAccepted :
    atCut (book order ⟨5,1⟩) (some byOrder) = some ([order],[order],[ask 10 100],true) ∧
    atCut (book order ⟨5,3⟩) (some byOrder) = some ([order],[order],[ask 10 59],true) ∧
    atCut (extra (book order ⟨5,3⟩)) (some (plus byOrder)) =
      some ([order],[order],[ask 10 59,ask 30 41],true) ∧
    atCut (book risk ⟨5,3⟩) (some byRisk) = some ([risk],[risk],[ask 10 59],true) ∧
    atCut (book order ⟨5,1⟩) (some byRisk) = none ∧
    atCut (book order ⟨5,3⟩) (some (plus byOrder)) = none ∧
    atCut {(book order) with events:=[order,order]} = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Foreign.PartialDefence.Before.Tests
