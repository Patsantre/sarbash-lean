import Dogma.CessionAuthorityCash
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Dogma.Cession.Priority.Power.Tests
open Exchange (File)
open Cession.Trials (m claim)

def setUp (id k who pos : Nat) : File :=
  ⟨claim 100,{m with id:=id,next:=who,date:=⟨5,pos⟩},k,k+100,
    ⟨3,who,true,true,100⟩,.sale 1 80 ⟨7,1⟩,some (.sale 1 80 ⟨7,1⟩)⟩
def x := setUp 11 23 6 1
def y := setUp 12 24 7 2
def paid (f : File) (n : Nat) : Item Delivery :=
  ⟨71,f.contract,⟨6,1⟩,⟨f.priceKey,f.m.next,3,.money 1,n⟩⟩
def get (a b : File) (p : Item Delivery) (v := Return.Test.list) :=
  (answer a b ⟨8,1⟩ [p] v).map fun z =>
    (z.holder,z.applicant,z.target,z.grounds.map (·.cause),z.recovery)

theorem singleLoss :
    get x y (paid y 80)=some (6,7,3,[.prior x.m,.authority],.due 80 0) ∧
    get x y (paid y 61)=some (6,7,3,[.prior x.m,.authority],.due 61 0) ∧
    get y x (paid y 61)=get x y (paid y 61) ∧
    get x y (paid y 80) .together=some (6,7,3,[.prior x.m,.authority],.outside) ∧
    get x (setUp 12 24 7 0) (paid x 80)=
      some (7,6,3,[.prior (setUp 12 24 7 0).m,.authority],.due 80 0) ∧
    get x (setUp 12 24 7 1) (paid y 80)=none := by
  repeat' first | apply And.intro | rfl

theorem confined :
    get x {y with assent:=none} (paid y 80)=none ∧
    get x {y with consent:={y.consent with quantity:=40}} (paid y 80)=none ∧
    get x {y with consent:={y.consent with willTake:=false}} (paid y 80)=none ∧
    get x {y with right:={y.right with b:={y.right.b with source:=56}}} (paid y 80)=none ∧
    get x (setUp 12 24 6 2) (paid y 80)=none ∧
    get x y (paid x 80)=none ∧ get x y (paid y 81)=none ∧
    get x y {paid y 80 with uid:=11}=none ∧
    get x y {paid y 80 with time:=⟨5,1⟩}=none ∧
    get x y {paid y 80 with what:={ (paid y 80).what with giver:=6}}=none := by
  repeat' first | apply And.intro | rfl
def early (n pos : Nat) :=
  let o := Exchange.Intention.sale 1 n ⟨5,pos⟩
  {x with offer:=o,assent:=some o}

def two (f g : File) :=
  let tail := {paid y 46 with uid:=72,time:=⟨6,2⟩}
  (answer f g ⟨8,1⟩ [paid y 29,tail] .list).map fun z => (z.holder,z.applicant,z.recovery)

theorem both :
    two x y=some (6,7,.due 75 0) ∧ two y x=two x y ∧
    two (early 1 1) y=two x y ∧ two (early 0 1) y=none ∧
    two y (early 0 1)=none ∧ two (early 1 0) y=none ∧ two y (early 1 0)=none ∧
    Exchange.formal (early 1 0) ⟨8,1⟩=true ∧
    Exchange.valid (early 1 0) ⟨8,1⟩ []=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Priority.Power.Tests
