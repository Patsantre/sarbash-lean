import Dogma.SecondaryCapital
set_option autoImplicit false
namespace Dogma.Secondary.Capital.Tests

def charter : Charter := ⟨2,8,71,[3,4],1,100,⟨1,0⟩⟩
def debt : Bond := ⟨70,7,20,.agreement,2,1,.doAct,.money 1,170⟩
def entry (i p n : Nat) : Entry := ⟨i,8,⟨2,i⟩,⟨71,p,2,.money 1,n⟩⟩
def a := entry 1 3 60
def b := entry 2 4 39
def c := entry 4 4 1
def ask (p k : Nat) (es : List Entry := [a,b,c]) :=
  covered charter debt p ⟨2,k⟩ es true

theorem owners :
    ask 3 3 = some true ∧ ask 4 3 = some true ∧ ask 5 3 = some false ∧
    ask 3 4 = some false ∧ ask 4 4 = some false ∧
    ask 3 4 [a,b,entry 4 3 1] = some false ∧
    (relation charter debt 3 ⟨2,3⟩ [a,b,c]).debt =
      (relation charter debt 4 ⟨2,3⟩ [a,b,c]).debt ∧
    volume debt ⟨2,4⟩ [a,b,c] = 0 ∧ regime .summary 3 .benefit = none := by
  repeat' first | apply And.intro | rfl

theorem recordCheck :
    ask 3 4 [a,b,{c with what:={c.what with recipient:=1}}] = some true ∧
    ask 3 4 [a,b,{c with what:={c.what with object:=.money 2}}] = some true ∧
    ask 3 4 [a,b,{c with what:={c.what with forKey:=70}}] = some true ∧
    ask 3 4 [a,b,{c with deal:=7}] = some true ∧
    ask 3 4 [a,b,{c with uid:=1}] = none ∧
    ask 3 4 [a,b,{c with time:=b.time}] = none ∧
    covered charter debt 3 ⟨2,4⟩ [a,b] false = none ∧
    covered {charter with owners:=[]} debt 3 ⟨2,4⟩ [a,b] true = none ∧
    covered charter {debt with debtor:=6} 3 ⟨2,4⟩ [a,b] true = none ∧
    covered charter {debt with key:=71, deal:=8} 3 ⟨2,4⟩ [a,b] true = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Secondary.Capital.Tests
