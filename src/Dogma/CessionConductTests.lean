import Dogma.CessionAdditional
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Dogma.Cession.Warranty
open Cession.Trials (m)
namespace Behaviour.Tests
def key : Risk := ⟨m,13,19⟩
def signal : EvidenceOfAction := ⟨44,17,7,3,2,19,⟨5,2⟩,⟨5,3⟩⟩
def before := {signal with id:=43,time:=⟨5,0⟩,established:=⟨5,1⟩}
def readAt (q s : Nat) (x := signal) :=
  (possible m key [before,x] ⟨5,q⟩ ⟨5,s⟩).map EvidenceOfAction.id

theorem dates :
    readAt 0 3=[] ∧ readAt 1 3=[43] ∧ readAt 2 2=[43] ∧ readAt 2 3=[43,44] ∧
    readAt 3 3=[43,44] ∧ readAt 3 2=[] ∧ readAt 2 3 {signal with action:=18}=[43] ∧
    readAt 2 3 {signal with actor:=2}=[43] ∧ readAt 2 3 {signal with deal:=18}=[43] ∧
    readAt 2 3 {signal with established:=⟨5,1⟩}=[43] := by
  repeat' first | apply And.intro | rfl
end Behaviour.Tests
namespace Additional.Tests
def law : Term := ⟨m,.statute 13,20,⟨6,1⟩⟩
def contract := {law with source:=.contract 13}
def act : Act := ⟨law,3,6,⟨6,1⟩,⟨6,2⟩⟩
def atDay (xs : List Act) (c := true) (t := 2) (s := 2) :=
  noticed law ⟨6,t⟩ ⟨6,s⟩ xs c
def listing (xs : List Act) :=
  let miss (r : Term) := found r ⟨6,2⟩ ⟨6,2⟩ xs true
  defects m (miss law++miss contract) 6 6 [13] true

theorem difference :
    atDay [] false=.unknown ∧ atDay [] true 1=.unknown ∧ atDay []=.yes ∧
    atDay [act] false=.no ∧ atDay [act]=.no ∧
    atDay [{act with done:=⟨6,2⟩}]=.yes ∧
    atDay [{act with recipient:=2}]=.yes ∧
    listing []=[.furtherLaw 13,.furtherPact 13] ∧ listing [act]=[.furtherPact 13] ∧
    listing [{act with term:=contract}]=[.furtherLaw 13] ∧
    listing [act,{act with term:=contract}]=[] := by
  repeat' first | apply And.intro | rfl
end Additional.Tests
end Dogma.Cession.Warranty
