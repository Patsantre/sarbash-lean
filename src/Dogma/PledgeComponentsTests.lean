import Dogma.PledgeComponentsScope
import Dogma.PledgeRollTests
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 6000000
namespace Dogma.Personal.Transfer.Collateral.Roll.ByArticle.Tests
open Roll.Tests (b oldDebt passed entry9 entry8)
def mixed (x y : Nat) : Case := {b with claim:=⟨70,0,0,30,0⟩,paid:=⟨x,0,0,y,0⟩}
def principal := mixed 60 0
def both := mixed 30 30
def note : KeyList := ⟨oldDebt,[(41,.principal),(42,.damages)]⟩
def a := {entry9 with pieces:=[41,42]}
def t := {entry8 with pieces:=[41,42]}
def doc (x y : Nat) : Book := ⟨a,[t],[⟨41,70,x⟩,⟨42,30,y⟩]⟩
def loss (p : Person) := {entry8 with pieces:=[42],scope:=⟨⟨8,7,p⟩,30,none⟩}
def losses (p x y : Nat) := {doc x y with rest:=[loss p]}
def row (n : Nat) (d : Leaf) (k q : Nat) : Row :=
  ⟨90+n,11,⟨3,n⟩,⟨d,passed,k,q⟩⟩
def proceeds (c w es) := (ByArticle.post c w note es).map total
def nilLoss := some (Status.resolved,[Interest.mk 40 60,Interest.mk 30 0])
def allLoss := some (Status.resolved,[Interest.mk 40 60,Interest.mk 0 30])
theorem byPayment :
    summary principal (losses 3 60 0) note=nilLoss ∧
    summary both (losses 3 30 30) note=allLoss ∧
    summary both (losses 0 30 30) note=allLoss ∧
    summary both (losses 3 60 0) note=none ∧
    summary principal (losses 3 30 30) note=none ∧
    summary both (losses 3 30 30) {note with debt:={oldDebt with key:=8}}=none ∧
    summary both (losses 3 30 30) {note with labels:=[(41,.principal)]}=none ∧
    summary both (losses 3 30 30) {note with labels:=[(41,.principal),(42,.interest)]}=none ∧
    summary both (losses 3 30 30) {note with labels:=[(41,.principal),(42,.damages),(42,.damages)]}=none := by
  repeat' first | apply And.intro | rfl

theorem oneAccount :
    (Roll.post both (doc 60 0) [row 1 a 41 50]).map total=some ⟨40,10⟩ ∧
    proceeds principal (doc 60 0) [row 1 a 41 50]=some ⟨40,10⟩ ∧
    proceeds both (doc 60 0) [row 1 a 41 50]=none ∧
    proceeds both (doc 30 30) [row 1 a 41 50]=none ∧
    proceeds both (doc 30 30) [row 1 a 41 29,row 2 t 41 2]=none ∧
    proceeds both (doc 30 30) [row 1 a 41 29,row 2 t 41 1,row 3 t 42 30]=some ⟨40,0⟩ ∧
    proceeds both (doc 30 30) [row 1 a 41 29,row 2 t 42 30]=some ⟨40,1⟩ := by
  repeat' first | apply And.intro | rfl

def split : Book := ⟨{a with pieces:=[41,42,43]},[{t with pieces:=[42,43,41]}],
    [⟨41,40,11⟩,⟨42,30,30⟩,⟨43,30,19⟩]⟩
def named := {note with labels:=(43,.principal)::note.labels}
def small (n : Nat) :=
  (ByArticle.post both split named
    [row 1 split.anchor 41 11,row 2 {t with pieces:=[42,43,41]} 43 n]).map total
theorem twoLots :
    small 19=some ⟨40,30⟩ ∧ small 20=none ∧ small 18=some ⟨40,31⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Collateral.Roll.ByArticle.Tests
