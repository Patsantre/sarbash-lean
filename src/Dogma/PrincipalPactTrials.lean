import Dogma.PrincipalPactBooks
import Dogma.PrincipalPactRider
import Dogma.GuaranteeRelayTests
import Dogma.GuaranteeReservedTests



set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 7000000
namespace Dogma.Guarantee.Revision.Pact.Trial
open Redraft Books Relay.Tests

def initial : Conditions := ⟨100,7,11⟩
def offered : Conditions := ⟨60,9,3⟩
def draft (n : Nat) : Offer Amendment Conditions :=
  ⟨bank,40,amended n,41,initial,offered⟩
def paper (n : Nat) (pos : Nat) : Signed Amendment Conditions :=
  ⟨draft n,2,3,⟨14,pos⟩,true,true⟩
def file (n : Nat) (rs : List (Signed Amendment Conditions) := [])
    (kind := RecordKind.complete) : File Conditions :=
  ⟨relay,100,[9],⟨amended n,letter⟩,draft n,⟨rs,kind⟩⟩
def cut : Moment := ⟨15,2⟩
def expect (n : Nat) (i : Option Conditions) :=
  some (Edition.mk 6 (changeSum bank n) Relay.right,i)

theorem lower :
    Relay.change relay (amended 90) 100 [9] ⟨amended 90,letter⟩ cut .words none=none ∧
    run (file 90) cut .words=expect 90 (some initial) ∧
    run (file 110) cut .words=expect 110 (some initial) ∧
    run (file 90) ⟨14,1⟩ .words=none ∧
    run (file 90) ⟨14,2⟩ .words=expect 90 (some initial) ∧
    run {file 90 with trail:=Relay.Tests.direct} cut .words=expect 90 none ∧
    run {file 90 with trail:=Relay.Tests.direct} cut .purpose=expect 90 (some initial) ∧
    run {file 90 with confirmation:=⟨amended 91,letter⟩} cut .words=none := by
  repeat' first | apply And.intro | rfl

theorem laterPaper :
    run (file 90 [paper 90 2]) cut .words=expect 90 (some initial) ∧
    run (file 90 [paper 90 3]) ⟨14,2⟩ .words=expect 90 (some initial) ∧
    run (file 90 [paper 90 3]) ⟨14,3⟩ .words=expect 90 (some offered) ∧
    run (file 90 [paper 91 3]) cut .words=expect 90 (some initial) ∧
    run (file 90 [{paper 90 3 with signer:=1}]) cut .words=expect 90 (some initial) ∧
    run (file 90 [{paper 90 3 with issuerAgrees:=false}]) cut .words=expect 90 (some initial) ∧
    run (file 90 [{paper 90 3 with paper:={draft 90 with after:={offered with fee:=8}}}])
      cut .words=expect 90 (some initial) ∧
    run (file 90 [] .partialList) cut .words=expect 90 none ∧
    run (file 90 [paper 90 3] .conflict) cut .words=expect 90 none := by
  repeat' first | apply And.intro | rfl

def sent (n : Nat) : Row := ⟨11,5,⟨14,4⟩,⟨5,3,1,.money 1,n⟩⟩
def repaid : Row := ⟨12,17,⟨14,5⟩,⟨1,2,3,.money 1,10⟩⟩
def rent : Row := ⟨13,17,⟨15,1⟩,⟨2,2,3,.money 1,2⟩⟩
def counter : Row := ⟨14,17,⟨15,2⟩,⟨3,3,2,.money 1,1⟩⟩
def frame (n := 80) : Frame := ⟨17,1,sent n,[repaid,rent,counter]⟩

theorem obligations :
    account (file 90) (frame 80) cut .words=some ⟨80,70,5,10⟩ ∧
    account (file 110) (frame 80) cut .words=some ⟨80,70,5,10⟩ ∧
    account (file 90) (frame 90) cut .words=some ⟨90,80,5,10⟩ ∧
    account (file 90) (frame 91) cut .words=none ∧
    account (file 110) (frame 105) cut .words=some ⟨105,90,5,10⟩ ∧
    account (file 90 [paper 90 3]) (frame 80) cut .words=some ⟨80,50,7,2⟩ ∧
    account (file 90) (frame 80) ⟨15,1⟩ .words=some ⟨80,70,5,11⟩ ∧
    account (file 90) {frame 80 with paid:=[repaid,rent,{counter with deal:=18}]}
      cut .words=some ⟨80,70,5,11⟩ ∧
    account (file 90) {frame 80 with paid:=[repaid,{rent with uid:=12},counter]}
      cut .words=none ∧
    account (file 90) {frame 80 with wire:={sent 80 with what:={(sent 80).what with recipient:=2}}}
      cut .words=none := by
  repeat' first | apply And.intro | rfl

namespace Other
open Reserved
def book := Reserved.Trial.file [{Reserved.Trial.via with withAssent:=true},Reserved.Trial.rev]
def offer (e : Edit) (channel : Key) := Reserved.Trial.ask book e .electronic (some channel)
def other (e : Edit) (channel := 8) : Rider.Packet Conditions :=
  let p := offer e channel
  ⟨book,.writing,100,[9],Reserved.Trial.reply p,⟨bank,40,p,41,initial,offered⟩,⟨[],.complete⟩⟩

theorem expiry :
    Rider.inside (other (.expiry 19)) ⟨14,1⟩=none ∧
    Rider.inside (other (.expiry 19)) ⟨14,2⟩=some initial ∧
    Rider.inside (other (.expiry 19) 7) cut=none ∧
    Rider.inside (other .cancel) cut=none ∧
    Rider.inside (other (.set 90)) cut=none := by
  repeat' first | apply And.intro | rfl
end Other
end Dogma.Guarantee.Revision.Pact.Trial
