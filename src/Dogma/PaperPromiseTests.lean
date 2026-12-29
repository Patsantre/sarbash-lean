import Dogma.PaperPromise
set_option autoImplicit false
namespace Dogma.Redress.Release.Document.Tests
open Trials (payments endDay wire special)

def sale : Sale :=
  ⟨{special with incident:={special.incident with debt:=
    {special.main with key:=55, object:=.other 81}}},55,81,1,⟨10,0⟩,none⟩
def give : Item Delivery := ⟨3,4,⟨19,0⟩,⟨7,2,3,.thing 1,1⟩⟩
def doc : Item Delivery := ⟨4,4,⟨9,0⟩,⟨55,2,3,.other 81,1⟩⟩
def xs := payments 3 6
def answer (s := sale) (es := xs) (t := endDay) :=
  outstanding s t es .both

theorem amounts :
    answer sale []=some (⟨3,6,0,0⟩,.yes) ∧
    answer sale [wire 1 15 11 3]=some (⟨3,6,3,0⟩,.yes) ∧
    answer sale [wire 2 18 12 6]=some (⟨3,6,0,6⟩,.yes) ∧
    answer sale xs=some (⟨3,6,3,6⟩,.yes) ∧
    outstanding sale endDay xs .economic=some (⟨3,6,3,6⟩,.yes) ∧
    answer sale (xs++[give]) ⟨18,1⟩=some (⟨3,6,3,6⟩,.yes) ∧
    answer sale (xs++[give]) ⟨19,0⟩=some (⟨3,6,3,6⟩,.no) ∧
    answer {sale with closed:=some ⟨18,1⟩}=some (⟨3,6,3,6⟩,.no) ∧
    answer {sale with f:={sale.f with arrangement:=.replace}}=some (⟨3,6,3,6⟩,.no) := by
  repeat' first | apply And.intro | rfl

def mislabeled : Sale := {sale with f:={sale.f with incident:={sale.f.incident with
    debt:={sale.f.incident.debt with key:=54}}}}

theorem key :
    answer mislabeled xs=none ∧ answer mislabeled (doc::xs)=none ∧
    answer {mislabeled with promised:=54} (doc::xs)=none ∧
    answer sale ({doc with what:={doc.what with forKey:=54}}::xs)=none ∧
    answer sale ({doc with deal:=42}::xs)=some (⟨3,6,3,6⟩,.yes) ∧
    answer sale (xs++[{give with what:={give.what with forKey:=56}}])=none ∧
    answer sale ({doc with time:=⟨11,1⟩,what:={doc.what with units:=2}}::xs)=none := by
  repeat' first | apply And.intro | rfl

def copy (i : Nat) := {doc with time:=⟨11,i⟩,uid:=18+i}

theorem two :
    answer sale [copy 1,copy 2] ⟨11,1⟩=some (⟨3,6,0,0⟩,.yes) ∧
    answer sale [copy 1,copy 2] ⟨11,2⟩=none ∧
    answer sale [copy 1,copy 2]=none ∧
    answer sale [give,{give with uid:=5,time:=⟨19,1⟩}]=none ∧
    answer sale [copy 1,give]=some (⟨3,6,0,0⟩,.no) := by
  repeat' first | apply And.intro | rfl

theorem obstacle :
    answer sale (doc::xs)=none ∧
    answer sale ({doc with time:=⟨11,0⟩}::xs)=none ∧
    answer sale ({doc with time:=⟨11,1⟩}::xs)=some (⟨3,6,3,6⟩,.yes) ∧
    answer sale ({doc with time:=⟨11,1⟩,uid:=2}::xs)=none ∧
    answer sale (xs++[{give with what:={give.what with recipient:=9}}])=none ∧
    answer sale (xs++[{give with what:={give.what with units:=2}}])=none ∧
    answer {sale with f:=special}=none ∧
    answer {sale with f:={sale.f with fineId:=55}}=none ∧
    answer {sale with f:={sale.f with incident:={sale.f.incident with debt:=
      {sale.f.incident.debt with key:=7}}}}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Release.Document.Tests
