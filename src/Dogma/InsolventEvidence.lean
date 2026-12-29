import Dogma.InsolventNetTests
set_option autoImplicit false
namespace Dogma.Plural.ShareBack.Fraction.Insolvent

theorem identified {d c s p l} (h : net d c s p=some l) :
    (∃ k,d.origin.b.file.object=.money k) ∧
    l.gone.returned=receivedBack d.origin c d.openFor ∧
    Risk.claim d.origin ⟨d.openFor,receivedBack d.origin c d.openFor,true⟩ p=some l.whole ∧
    l.whole.total+receivedBack d.origin c d.openFor=d.origin.b.file.face := by
  obtain ⟨g,y,_⟩ := (settled ..).mp h
  obtain ⟨_,⟨z,k,_⟩,_⟩ := (finish_iff ..).mp g
  have m := ((Cash.money ..).mp k).2.1
  have eq := (loss g).2.2.1
  have w := (Risk.exclusion ..).mp y
  obtain ⟨_,a,_,_,n⟩ := w
  have e := (Risk.balance a).2.2.2.2.2
  unfold failure at y e
  rw [eq] at y e
  refine ⟨m,eq,y,?_⟩
  rw [n]
  unfold failure
  rw [eq]
  exact e

theorem cannotReplace {d c s p l x} (h : net d c s p=some l)
    (also : Risk.claim d.origin ⟨d.openFor,x,true⟩ p=some l.whole) :
    x=receivedBack d.origin c d.openFor := by
  obtain ⟨_,_,_,k⟩ := identified h
  obtain ⟨_,a,_,_,e⟩ := (Risk.exclusion ..).mp also
  have q := (Risk.balance a).2.2.2.2.2
  rw [e] at k
  exact Nat.add_left_cancel (q.trans k.symm)

namespace Trial
open Pair (wire)
def many (o : Object) (debt : Nat) (others : List Person) (x : Nat) :=
  let b : Passive.Debt := ⟨{trio with group:={trio.group with payers:=⟨10,others⟩},face:=debt,object:=o},{agreed:=true}⟩
  let es := [Passive.Trials.act 1 (.paid 10 20 o debt),Passive.Trials.act 4 (.paid 12 10 o x)]
  let d := {book [] with origin:={ (book []).origin with b:=b,steps:=es}}
  (net d endAt endAt 11).map fun l => (l.gone,l.whole,openPart l)

theorem changes :
    many (.money 1) 25 [11,12,13,14] 1=some (⟨5,1,4⟩,⟨24,4⟩,⟨24,4⟩) ∧
    many (.money 1) 25 [11,12,13,14] 5=some (⟨5,5,0⟩,⟨20,4⟩,⟨20,4⟩) ∧
    many (.money 1) 1200 [11,12,13] 105=some (⟨300,105,195⟩,⟨1095,3⟩,⟨1095,3⟩) ∧
    many (.money 1) 1200 [11,12,13] 200=some (⟨300,200,100⟩,⟨1000,3⟩,⟨1000,3⟩) ∧
    many (.thing 7) 1200 [11,12] 105=none ∧ many (.work 7) 1200 [11,12] 105=none ∧
    many (.service 7) 1200 [11,12] 105=none := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Plural.ShareBack.Fraction.Insolvent
