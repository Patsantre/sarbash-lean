import Dogma.FixedOther
import Dogma.FixedOfferTests
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3500000
namespace Dogma.Timing.Fixed.Other.Tests
open Actor
open Fixed.Tests (record range forty)

def order := {instruction true false with deal:=2}
def make (n : Nat) (history : List (Item Delivery)) (person := 20)
    (capacity : Recipient.Capacity := .valid) (day := 5) (site := 1) : Route :=
  let d := record day n
  let e := {d.proposal with what:={d.proposal.what with giver:=30,recipient:=person}}
  let r := {d with proposal:=e,history:=history,whereAt:=site}
  let t : Foreign.Tender :=
    {frame:=⟨rest r,e,[],[order]⟩,due:=⟨7,9⟩}
  ⟨r,range,t,⟨rest r,[⟨68,20,7,2,capacity⟩],[],false⟩⟩

def partialPaid := make 60 [forty]
def whole := make 100 []
def other := make 60 [forty] 68
def act (q : Route) (a : Reply) (refusal := true) : ReplyAct :=
  ⟨q.raw.proposal,q.raw.proposal.what.recipient,a,refusal⟩
def read (q : Route) (a : Reply) (refusal := true) :=
  inspect .listed q (act q a refusal)
def refused (q : Route) (n : Nat) : List Result := [⟨q.raw.proposal,.order,false,true,n⟩]

theorem original :
    Foreign.must .listed whole.offer=true ∧
    answer whole.raw range .refused=none ∧
    answer (projected whole) range .refused=some (false,true) ∧
    read whole .refused=refused whole 100 ∧
    read partialPaid .refused false=refused partialPaid 60 ∧
    read partialPaid .received=[⟨partialPaid.raw.proposal,.order,true,false,0⟩] ∧
    read partialPaid .waiting=[⟨partialPaid.raw.proposal,.order,false,false,60⟩] ∧
    read (make 59 [forty]) .refused=[] ∧ read (make 100 [forty]) .refused=[] ∧
    read (make 60 []) .refused=[] ∧ read (make 60 [forty] 20 .valid 5 2) .refused=[] := by
  repeat' first | apply And.intro | rfl

def stage (a b : Moment) := make 60 [forty] 68 (.period a b)
theorem speaker :
    read other .refused=refused other 60 ∧
    read other .refused false=[] ∧
    read other .received false=[⟨other.raw.proposal,.order,true,false,0⟩] ∧
    read (make 60 [forty] 68 .forged) .refused=[] ∧
    read (make 60 [forty] 77) .refused=[] ∧ read (make 60 [forty] 30) .refused=[] ∧
    read (stage ⟨5,0⟩ ⟨5,1⟩) .refused=[] ∧
    read (stage ⟨5,1⟩ ⟨5,2⟩) .refused=refused other 60 ∧
    inspect .listed other (act partialPaid .refused)=[] ∧
    inspect .listed other {act other .refused with speaker:=20}=[] ∧
    inspect .listed partialPaid (act whole .refused)=[] := by
  repeat' first | apply And.intro | rfl

def alternative (t : Foreign.Tender) := read {partialPaid with offer:=t} .refused
def change (ds : List (Item Order)) :=
  alternative {partialPaid.offer with frame:={partialPaid.offer.frame with directions:=ds}}
def employee : Employment := ⟨30,10,7,2,true,⟨4,0⟩,none⟩
def refusedAt (d : Nat) := read (make 60 [forty] 20 .valid d) .refused

theorem boundaries :
    refusedAt 4=[] ∧ refusedAt 7=refused (make 60 [forty] 20 .valid 7) 60 ∧ refusedAt 8=[] ∧
    change []=[] ∧ change [{order with time:=⟨5,1⟩}]=[] ∧
    change [{order with uid:=8}]=[] ∧ change [{order with uid:=10}]=[] ∧
    change [{order with deal:=17}]=[] ∧ change [{order with time:=⟨5,0⟩}]=refused partialPaid 60 ∧
    alternative {partialPaid.offer with selectPerson:=[.law]}=[] ∧
    alternative {partialPaid.offer with frame:={partialPaid.offer.frame with jobs:=[employee]}}=[] ∧
    alternative {partialPaid.offer with frame:={partialPaid.offer.frame with principal:=range.claim}}=[] ∧
    alternative {partialPaid.offer with due:=⟨5,0⟩}=[] ∧
    read (make 60 [{forty with time:=⟨5,1⟩}]) .refused=[] ∧
    read (make 100 [{forty with time:=⟨5,2⟩}]) .refused=refused whole 100 := by
  repeat' first | apply And.intro | rfl

end Dogma.Timing.Fixed.Other.Tests
