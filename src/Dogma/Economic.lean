import Dogma.RestoredBalance
import Dogma.PersonChecks
import Dogma.InjuryRestore


set_option autoImplicit false
namespace Dogma.Quality.Economic
open Returns

def shift (x : Entry) (p : Person) (o : Object) (n : Nat) : Int :=
  if o=x.what.object then
    (if p=x.what.recipient then (n:Int) else 0) -
    (if p=x.what.giver then (n:Int) else 0)
  else 0

def change (x y : Entry) (xs : List Entry) (t : Moment) (p : Person) (o : Object) :=
  let ys := here x xs t
  shift x p o x.what.units + shift y p o y.what.units -
    shift x p o (volume (inverse x) t ys) - shift y p o (volume (inverse y) t ys)

theorem rest (x y xs t) (h : restored x y xs t=some true) (p o) (initial : Int) :
    initial+change x y xs t p o=initial := by
  obtain ⟨_,a,b⟩ := (Returns.exact ..).mp h
  rw [←received_iff] at a b
  simp only [change,a,b];omega

theorem distinctObjects (x y xs t) (h : Log x y xs t) (d : x.what.object≠y.what.object)
    (first : change x y xs t x.what.giver x.what.object=0)
    (second : change x y xs t y.what.giver y.what.object=0) :
    restored x y xs t=some true := by
  have n := h.2.2.2.1
  have m : y.what.giver≠y.what.recipient := by rw [←h.2.1,←h.2.2.1];exact Ne.symm n
  rw [Returns.exact,←received_iff,←received_iff]
  simp [change,shift,n,m,d,Ne.symm d] at first second
  exact ⟨h,by omega,by omega⟩

theorem finish (v o e t) (h : period v o e t=true) :
    (count o e o.due).openAmount=0 := discharges v o e ((Bool.and_eq_true ..).mp h).2

def a := {x1 with what:={x1.what with object:=.money 1,units:=10}}
def b := {y1 with what:={y1.what with object:=.money 1,units:=7}}
def partials := [b,reversePay 13 2 12]
def cut : Moment := ⟨6,3⟩

theorem netOnly :
    change a x2 partials cut 10 (.money 1)=0 ∧ change a x2 partials cut 20 (.money 1)=0 ∧
    restored a x2 partials cut=some false ∧
    compute a x2 partials cut=some (⟨7,3,0⟩,⟨12,3,0⟩) ∧
    change x1 x2 [y1,y2,again] cut 10 (.money 1)= -15 ∧
    change x1 x2 [y1,y2,again] cut 20 (.money 1)=15 := by decide
end Dogma.Quality.Economic
