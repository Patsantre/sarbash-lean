import Dogma.AstreinteChoice
import Dogma.AstreinteCases
set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Tests
open Trials

def ruling : Case :=
  ⟨claim Cases.part,22,date,true,some ⟨22,7,3,⟨7,1⟩⟩,.creditor 3,1,9,.perDay⟩
def middle (_ : Case) (n : Nat) : Rating :=
  ⟨decide (9≤n),decide (n≤11),decide (10≤n)⟩
def file : File := ⟨ruling,⟨.perDay,1,9,10⟩,middle⟩
def less : File := {file with valuation:=fun _ n => ⟨true,n==10,true⟩}
def yearly : File := {file with gain:={file.gain with schedule:=.single}}
def single : File := {yearly with case:={ruling with scale:=.single}}
def casesOf (f := ruling) := list reading .principles {file with case:=f} 14

theorem choice :
    casesOf ruling=[11,10,0] ∧ list reading .exceeds file 14=[11,0] ∧
    list reading .principles file 10=[10,0] ∧ allowed reading .principles file 11=true ∧
    casesOf {ruling with motion:=none}=[0] ∧ casesOf {ruling with route:=.treasury}=[0] ∧
    casesOf {ruling with route:=.creditor 9}=[0] ∧
    casesOf {ruling with motion:=some ⟨22,7,2,⟨7,1⟩⟩}=[0] ∧
    casesOf {ruling with motion:=some ⟨22,8,3,⟨7,1⟩⟩}=[0] ∧
    casesOf {ruling with motion:=some ⟨22,7,3,⟨8,1⟩⟩}=[0] ∧
    casesOf {ruling with inKind:=false}=[] ∧
    casesOf {ruling with number:=7}=[] ∧
    test reading .principles {file with case:={ruling with inKind:=false}} 0=.noOrder := by
  repeat' first | apply And.intro | rfl

def rate (r : Rating) := test reading .principles {file with valuation:=fun _ _ => r} 10
theorem constraints :
    rate ⟨true,true,true⟩=.eligible true ∧ rate ⟨false,true,true⟩=.eligible false ∧
    rate ⟨true,false,true⟩=.eligible false ∧ rate ⟨true,true,false⟩=.eligible false ∧
    test reading .exceeds file 10=.eligible false ∧
    test reading .exceeds file 11=.eligible true ∧
    test reading .exceeds yearly 11=.incomparable ∧
    test reading .exceeds single 11=.eligible true ∧
    test reading .exceeds {file with gain:={file.gain with unit:=2}} 11=.incomparable ∧
    test reading .exceeds {file with gain:={file.gain with start:=10}} 11=.incomparable ∧
    test reading .principles yearly 11=.eligible true := by
  repeat' first | apply And.intro | rfl

theorem fork :
    rows reading [file,less] 14=[([11,10,0],[11,0]),([10,0],[0])] ∧
    assess reading .principles [file,less] 10=some .yes ∧
    assess reading .principles [file,less] 11=some .unknown ∧
    assess reading .exceeds [file,less] 10=some .no ∧
    assess reading .exceeds [file,yearly] 11=none ∧
    assess reading .principles [] 11=some .conflict := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Nature.Choice.Tests
