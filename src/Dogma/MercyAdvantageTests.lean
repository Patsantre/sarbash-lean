import Dogma.MercyAdvantage
import Dogma.MilestoneTrials
set_option autoImplicit false
namespace Dogma.Mercy.Forecast

def reciprocal (p q : Pact) (b d : Bond) (t : Moment) (rights : List Interest)
    (unit : Key) (c e : Nat) :=
  if b.object=.money unit ∧ d.object=.money unit then exchanged p q b d t rights c e
  else none

theorem reciprocal_iff (p q b d t rights unit c e i j) :
    reciprocal p q b d t rights unit c e=some (i,j,true,true) ↔
    b.object=.money unit ∧ d.object=.money unit ∧
      Mercy.both p q b d t rights=some (i,j) ∧
      b.units-i<d.units-j+c ∧ d.units-j<b.units-i+e := by
  unfold reciprocal
  split
  · rename_i h
    simp [h.1,h.2,exchange]
  · rename_i h
    exact iff_of_false (by simp) (fun g => h ⟨g.1,g.2.1⟩)

namespace Tests
open Milestones.Tests (terms loan cut coin outsider)

def fine : Bond := {loan with key:=8,units:=10}
def clause (g : Bool) : Clause :=
  ⟨{terms 10 with key:=8,purpose:=⟨g,true,true⟩},loan,fine,⟨4,0⟩,⟨5,3⟩⟩
def worlds := [[coin 89 3],[coin 90 3]]
def actual (xs : Entries) (k:=0) (g:=false) : Situation :=
  ⟨clause g,1,cut,[],xs,worlds,k⟩
def now := actual [coin 90 3]

theorem contrary :
    result now=some (⟨5,3⟩,10,true,true) ∧
    result {now with counterfactual:=[[coin 90 2],[coin 90 3]]}=
      some (⟨5,3⟩,10,false,true) ∧
    result {now with counterfactual:=[[]]}=some (⟨5,3⟩,10,true,true) ∧
    result {now with counterfactual:=[]}=none ∧
    service {now with counterfactual:=[]}=some (⟨5,3⟩,10) ∧
    result {now with counterfactual:=[[coin 90 1 8]]}=none ∧
    result {now with counterfactual:=[[coin 89 2,coin 1 2]]}=none ∧
    result {now with money:=2}=none ∧
    result (actual [coin 89 3])=none ∧
    result (actual [coin 90 4])=none ∧
    result (actual [coin 45 2,coin 45 3])=some (⟨5,3⟩,10,true,true) ∧
    result (actual [coin 88 1,coin 2 2 8])=none := by
  repeat' first | apply And.intro | rfl

def shared (k : Nat) := actual [coin 2 1 8,coin 90 3] k

theorem cost :
    result (shared 7)=some (⟨5,3⟩,8,true,true) ∧
    result (shared 8)=some (⟨5,3⟩,8,true,false) ∧
    result (shared 9)=some (⟨5,3⟩,8,true,false) ∧
    result (actual [coin 10 2 8,coin 90 3])=some (⟨5,3⟩,0,true,false) ∧
    result (actual [coin 90 2,coin 2 3 8])=some (⟨5,2⟩,10,true,true) := by
  repeat' first | apply And.intro | rfl

theorem motive (g : Bool) :
    result (actual [coin 90 3] 0 g)=some (⟨5,3⟩,10,true,true) ∧
    gift (clause g).pact.purpose (clause g).pact.debtorYes=g := by
  cases g <;> exact ⟨rfl,rfl⟩

def reverseDebt : Bond := {loan with debtor:=3,creditor:=2,key:=9,units:=12}
def reply : Pact := {terms 12 with byCreditor:=2,toDebtor:=3,key:=9}
def deal (fee : Nat) := reciprocal (terms 90) reply loan reverseDebt cut [] 1 fee 0

theorem expense :
    deal 0=some (0,0,false,true) ∧ deal 78=some (0,0,false,true) ∧
    deal 79=some (0,0,true,true) ∧
    reciprocal (terms 90) reply loan {reverseDebt with object:=.money 2} cut [] 1 79 0=none ∧
    reciprocal (terms 90) {reply with id:=41} loan reverseDebt cut [] 1 79 0=none ∧
    reciprocal (terms 90) reply loan reverseDebt cut [outsider] 1 79 0=none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Mercy.Forecast
