import Dogma.VaryingSides
set_option autoImplicit false
namespace Dogma.Plural.Formation.Tests
open Parties

def b : Base := ⟨8,3,1,100⟩
def partners : Side := ⟨10,[11]⟩
def both : Side := ⟨20,[21]⟩
def first : Credit := ⟨partners,⟨20,[]⟩,40,[(10,40),(11,40),(20,40)]⟩
def second : Credit := {first with banks:=both,signatures:=(21,40)::first.signatures}
def report (x : Option File) := x.map fun f => (shape f.group,solidary f.group)

theorem signatures :
    report (credit b first)=some ((true,false),.unknown) ∧
    report (credit b second)=some ((true,true),.unknown) ∧
    credit b {first with signatures:=[(10,40),(11,41),(20,40)]}=none ∧
    credit b {first with signatures:=(10,40)::first.signatures}=none ∧
    credit b {first with banks:=both}=none ∧
    credit b {second with banks:=⟨20,[20]⟩}=none ∧
    credit b {first with banks:=⟨11,[]⟩,signatures:=[(10,40),(11,40)]}=none := by
  repeat' first | apply And.intro | rfl

def x : Conduct := ⟨10,88,7,true⟩
def y : Conduct := ⟨11,88,7,true⟩
def a : Incident := ⟨20,21,true,7,7,88,⟨10,[]⟩,[x],false,[]⟩
def c : Incident := {a with wrongdoers:=partners,acts:=[x,y],joint:=true}
theorem common :
    report (injury b a)=some ((false,true),.unknown) ∧
    report (injury b c)=some ((true,true),.yes) ∧
    injury b c=injury b {c with willing:=[10,11]} ∧
    injury b {c with title:=8}=none ∧
    injury b {c with acts:=[x,{y with event:=89}]}=none ∧
    injury b {c with acts:=[x,{y with thing:=8}]}=none ∧
    injury b {c with acts:=[x,{y with caused:=false}]}=none ∧
    injury b {c with joint:=false}=none ∧ injury b {c with common:=false}=none ∧
    injury b {c with second:=20}=none ∧ injury b {c with second:=10}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Formation.Tests
