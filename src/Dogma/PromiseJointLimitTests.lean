import Dogma.PromiseJointLimit
import Dogma.PromiseBookTests
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000
namespace Dogma.Personal.Promise.Portfolio.Articles.Tests
open Dogma.Personal.Promise.Portfolio.Tests (data receipt)
open Obligations.Surety (Component Receipt)
def first : Bill := ⟨{old with debt:=loan 7 80},⟨80,9,0,0,0⟩⟩
def second : Bill := ⟨fresh,⟨15,0,0,0,0⟩⟩
def sameNumber : Bill := ⟨{fresh with debt:={fresh.debt with deal:=14,key:=7}},⟨5,0,0,0,0⟩⟩
def applyTo (c : Component) (k : Nat) (i : Option Key := none) : Item (Receipt Key) :=
  ⟨23,11,⟨2,3⟩,⟨7,2,c,k,i⟩⟩
def form (j : List (Item (Receipt Key)) := []) := {data with journal:=j}
def reading (f : Credit) :=
  (maximum f 100 [first],(f.deed.amount f.cut.day [project f first] (events f)).toOption)
theorem allFive :
    reading (form [])=(some 89,some 89) ∧
    reading (form [receipt 100 12])=(some 88,some 88) ∧
    reading (form [receipt 101 12])=(some 89,some 89) ∧
    reading (form [receipt 100 12 ⟨3,8⟩])=(some 89,some 89) ∧
    reading (form [receipt 100 12 ⟨3,7⟩])=(some 88,some 88) ∧
    reading (form [applyTo .principal 11])=(some 78,some 78) ∧
    reading (form [applyTo .interest 7 (some 100)])=(some 82,some 82) ∧
    reading {form [] with deed:={bank with covers:=Volume.debt}}=(some 80,some 80) ∧
    maximum (form []) 100 [{first with gross:=⟨5,4,7,18,6⟩}]=some 33 := by
  repeat' first | apply And.intro | rfl

theorem otherDeeds :
    maximum (form [applyTo .principal 11]) 100 [first,sameNumber]=some 83 ∧
    maximum (form [applyTo .principal 11]) 100 [sameNumber,first]=some 83 ∧
    maximum (form []) 100 [first,first]=none ∧
    maximum (form [applyTo .interest 10]) 100 [first]=none ∧
    maximum (form [applyTo .principal 81]) 100 [first]=none ∧
    maximum {form [] with later:=false} 100 [second,first]=some 89 ∧
    maximum {form [] with before:=false} 100 [second,first]=some 15 ∧
    maximum {form [] with cut:=⟨3,1⟩} 100 [second,first]=some 0 ∧
    maximum (form []) 100 [{first with file:={first.file with debt:={first.file.debt with debtor:=5}}}]=some 0 := by
  repeat' first | apply And.intro | rfl

theorem allocation :
    accept data 100 [first,second] [80,0,0,0,0,0,0,0,0,0]=true ∧
    accept data 100 [first,second] [56,9,0,0,0,15,0,0,0,0]=true ∧
    accept data 100 [first,second] [57,9,0,0,0,15,0,0,0,0]=false ∧
    accept data 100 [first,second] [55,9,0,0,0,15,0,0,0,0]=false ∧
    accept data 100 [first,second] [55,10,0,0,0,15,0,0,0,0]=false ∧
    accept data 100 [first,second] [55,9,0,1,0,15,0,0,0,0]=false ∧
    maximum (form [receipt 100 100]) 100 [first,second]=some 0 ∧
    maximum (form [receipt 100 101]) 100 [first,second]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Promise.Portfolio.Articles.Tests
