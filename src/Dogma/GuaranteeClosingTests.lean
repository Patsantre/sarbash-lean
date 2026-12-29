import Dogma.GuaranteePossession
import Dogma.GuaranteeEffectTests
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 13000000
namespace Dogma.Guarantee.End.Accord.Closing.Trial
open Accord.Trials (initial signed free actual pact)
open Window.Example (part last tick)
def unbound : File := ⟨initial false,none,none⟩
def a : Waiver := ⟨End.reply,⟨14,2⟩⟩
def one := {unbound with letter:=some a}
def two := {unbound with source:=free}
def rider : Deal :=
  ⟨⟨{End.offer with text:=7},⟨13,1⟩,{End.reply with text:=7,made:=⟨13,2⟩}⟩,⟨13,3⟩⟩
def clause (x : File) := {x with clause:=some rider}
def close (x : File) (v : Accord.Delivery) :=
  {x with source:={x.source with items:=[v]}}
def atCut (x : File) (d i : Nat) := {x with source:={x.source with cut:=⟨d,i⟩}}
def pay (x : File) (ys : Ledger.History) := {x with source:={x.source with history:=ys}}
def check (x : File) (r:=Reading.term) :=
  (report r x).map fun z => (z.1,z.2.1,z.2.2.map (fun e => e.uid))
def seen : Shown := ⟨1,page unbound.source,.yes,⟨15,1⟩⟩
def loose := some (false,0,([] : List Key))
def done := some (true,0,([] : List Key))

theorem receipt :
    check (atCut one 14 1)=loose ∧ check (atCut one 14 2)=done ∧
    check one .always=loose ∧ check (close one actual) .always=done ∧
    check {one with letter:=some {a with word:={End.reply with sender:=2}}}=loose ∧
    check {one with letter:=some {a with word:={End.reply with toParty:=2}}}=loose ∧
    check {one with letter:=some {a with word:={End.reply with authorized:=false}}}=loose ∧
    check {one with letter:=some {a with word:={End.reply with operative:=false}}}=loose ∧
    check {one with letter:=some {a with arrives:=⟨14,0⟩}}=loose ∧
    check {one with source:=free}=none := by
  repeat' first | apply And.intro | rfl

theorem bothWills :
    check (clause one)=loose ∧ check (clause two)=loose ∧ check two=done ∧
    check (close (clause one) actual)=done ∧ check (close (clause two) actual)=done ∧
    check (close (clause two) {actual with item:={actual.item with item:=.copyOnly}})=loose ∧
    check (close (clause one) {actual with item:={actual.item with recipient:=2}})=loose ∧
    check {two with clause:=some {rider with wording:=
      {rider.wording with acceptance:={rider.wording.acceptance with sender:=2}}}}=done ∧
    check {one with clause:=some pact}=none ∧
    check (close unbound actual)=loose := by
  repeat' first | apply And.intro | rfl

theorem sameInstrument :
    Closing.compare .term (pay unbound [part]) seen=some (true,false) ∧
    Closing.compare .term (pay unbound [part,last 1]) seen=some (true,true) ∧
    Closing.compare .term unbound {seen with person:=2}=some (false,false) ∧
    Closing.compare .term unbound {seen with paper:=page signed}=some (false,false) ∧
    Closing.compare .term (close unbound actual) seen=some (false,false) ∧
    check (pay unbound [part,{last 1 with uid:=8}])=some (true,100,[]) ∧
    globalKeys (pay unbound [part,{last 1 with uid:=8}])=false ∧
    check (pay unbound [part,{last 1 with uid:=1}])=none ∧
    check (pay unbound [part,{last 1 with what:={(last 1).what with call:=9}}])=none ∧
    check (pay unbound [part,{last 1 with what:={(last 1).what with beneficiary:=2}}])=some (false,99,[]) := by
  repeat' first | apply And.intro | rfl

theorem beforeReturn :
    check (pay one [part,last 1])=some (true,100,[]) ∧
    check (pay one [part,last 2])=some (true,99,[2]) ∧
    check (pay one [part,last 3])=some (true,99,[2]) ∧
    check (pay (clause one) [part,last 3])=some (true,100,[]) ∧
    check (pay (clause two) [part,last 3])=some (true,100,[]) ∧
    check (atCut (clause one) 21 0)=done ∧
    check (atCut (clause one) 20 9)=loose := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.End.Accord.Closing.Trial
