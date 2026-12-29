import Dogma.SlicePresenceBook
import Dogma.ThirdSliceTests

set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1700000
namespace Dogma.Deposit.Third.Slice.Present.Tests
open Presence

def now : Moment := ⟨10,1⟩
def earlier : Moment := ⟨10,0⟩
def afterTime : Moment := ⟨10,2⟩
def atPlace : Visit := ⟨Venue.pay,now,21,[],[]⟩
def file : File := ⟨{visit:=atPlace,prevents:=[.absence]},none,⟨40,.notary,false⟩,none⟩
def order : Item Actor.Order := ⟨65,17,⟨9,3⟩,⟨10,31,20,7,18,9,false,true⟩⟩
def propose (n : Nat) : Foreign.Tender :=
  {frame:={Actor.forDebtor (.money 1) 31 10 n with directions:=[order]},
   due:=now, partRules:=[⟨.terms,7,some 10,some 41⟩]}
def part := propose 41
def own : Foreign.Tender := {part with frame:={part.frame with directions:=[]}}
def pay (n : Nat) : Contribution := ⟨⟨93,17,now,⟨7,31,40,.money 1,n⟩⟩,20,true⟩
def stamp := pay 41
def rep : Agent := ⟨⟨32,20,7,17,.valid⟩,⟨8,2⟩,none⟩
def away : File :=
  {file with context:={visit:={atPlace with present:=[20],mandates:=[rep]},unable:=true,prevents:=[.absence,.incapacity]}}

def shown := {away with context:={away.context with visit:={away.context.visit with present:=[20,32]}}}
def noAgent := {away with context:={away.context with visit:={away.context.visit with mandates:=[]}}}
def reason : List (Foreign.Reason × Kind) := [(.order,.absence)]
def test (r : Approach) (f : File) (ds : List Contribution) (t := now) :=
  decideBook r .listed f part ds t

theorem twoReadings (v : Foreign.Reading) :
    debtorAt .physical away part=false ∧ allow .physical v away part=false ∧
    debtorAt .capable away part=true ∧ allow .capable v away part=true ∧
    allow .capable v shown part=false ∧ allow .physical v shown part=false ∧
    allow .capable v away own=false ∧ debtorAt .capable away own=true := by
  cases v <;> repeat' first | apply And.intro | rfl

theorem onlyOnce :
    test .physical away [stamp]=some ⟨[],0,100⟩ ∧
    test .capable away []=some ⟨reason,0,100⟩ ∧
    test .capable away [stamp] earlier=some ⟨reason,0,100⟩ ∧
    test .capable away [stamp]=some ⟨reason,41,59⟩ ∧
    test .capable shown [stamp]=some ⟨[],0,100⟩ ∧
    test .capable away [stamp,stamp]=none ∧
    test .capable noAgent [stamp]=some ⟨[(.order,.absence),(.order,.incapacity)],41,59⟩ := by
  repeat' first | apply And.intro | rfl

theorem limits :
    test .capable away [{stamp with accepted:=false}]=some ⟨reason,0,100⟩ ∧
    test .capable away [{stamp with forWhom:=21}]=some ⟨reason,0,100⟩ ∧
    test .capable away [pay 40]=some ⟨reason,0,100⟩ ∧
    test .capable away [{stamp with receipt:={stamp.receipt with time:=afterTime}}] afterTime=
      some ⟨reason,0,100⟩ ∧
    test .capable away [{stamp with receipt:={stamp.receipt with uid:=65}}]=some ⟨reason,0,100⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Deposit.Third.Slice.Present.Tests
