import Dogma.PledgeAccounting
import Dogma.EstateTrials
set_option autoImplicit false

namespace Dogma.Personal.Transfer.Collateral.Damage.Trial
open Collateral.Trial

def lost (d p old money senior : Nat) (share : Option Nat := none) : Input :=
  let f := matter d p p
  let x : Lost.Link :=
    ⟨f.payment.primary.b,2,3,9,9,7,3,⟨1,1⟩,⟨1,2⟩,⟨0,2⟩,⟨1,3⟩,some ⟨1,1⟩,
      .ended,true,false,false,⟨money,senior⟩,⟨0,0⟩⟩
  ⟨Inheritance.Trial.data,none,f,collateral old share,collateral 0,x⟩

def all := lost 10 5 10 6 5
def split (x : Option Nat) := lost 3 2 2 2 1 x
def act (a : Person) (m : Moment) : Offer :=
  ⟨⟨⟨90,11,⟨1,4⟩,⟨7,0,1,.money 1,10⟩⟩,true,false⟩,[⟨90,a,m⟩]⟩
def event (x : Lost.Link) := {all with facts:=x}
def summary (i : Input) (v := Test.allClaims) (w := From.start) (l := Lost.law) :=
  (compare w l i v).map fun r => (r.before.toNew,r.after.toNew,r.reduction,r.payable)
def actual (i : Input) :=
  Lost.relief Lost.law i.facts i.file.payment.paid.attributed

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
theorem book :
    actual all=1 ∧ summary all=[(1,0,1,4)] ∧
    actual (lost 10 5 10 6 0)=5 ∧ summary (lost 10 5 10 6 0)=[(1,0,1,4)] ∧
    summary (split (some 1))=[(1,0,1,1)] ∧
    summary (split (some 2))=[(0,0,0,2)] ∧
    actual (split (some 1))=1 ∧ actual (split (some 2))=1 ∧
    summary (split none)=[(0,0,0,2),(1,0,1,1)] ∧
    summary (lost 3 2 2 2 0 (some 2)) .securedOnly=[(2,0,2,0)] ∧
    summary (lost 3 2 2 2 0 (some 2)) .allClaims=[(0,0,0,2)] := by
  repeat' first | apply And.intro | rfl

theorem wrong :
    summary (event {all.facts with b:={all.facts.b with deal:=999}})=[] ∧
    summary (event {all.facts with b:={all.facts.b with debtor:=4}})=[] ∧
    summary (event {all.facts with b:={all.facts.b with key:=70},securedDebt:=70})=[] ∧
    summary (event {all.facts with pledge:=99,affectedPledge:=99})=[] ∧
    summary (event {all.facts with owner:=4,grantor:=4})=[] ∧
    summary (event {all.facts with signed:=⟨1,0⟩,relianceAsOf:=some ⟨1,0⟩})=[] ∧
    summary (event {all.facts with starts:=⟨0,4⟩})=[] ∧
    summary (event {all.facts with changed:=⟨1,1⟩})=[] ∧
    summary (event {all.facts with changed:=⟨2,1⟩})=[] ∧
    summary (event {all.facts with changed:=⟨3,0⟩})=[] ∧
    summary (event {all.facts with since:=⟨1,2⟩})=[(1,0,1,4)] ∧
    summary (event {all.facts with since:=⟨1,2⟩}) .allClaims .signing=[] := by
  repeat' first | apply And.intro | rfl

def yields (k : Person) (m : Moment) := summary {all with offer:=some (act k m)}
def late :=
  let f := all.file.payment
  let p := {f.primary with terms:={f.primary.terms with due:=⟨3,0⟩}}
  {all with file:={all.file with payment:={f with primary:=p}}}

theorem stop :
    yields 1 ⟨2,0⟩=[] ∧ yields 1 ⟨2,2⟩=[(1,0,1,4)] ∧
    yields 0 ⟨2,0⟩=[(1,0,1,4)] ∧
    (titleOf late.file).isSome=true ∧ summary late=[] := by
  repeat' first | apply And.intro | rfl

def lease (p : Nat) : Input :=
  {all with now:=all.old,facts:={all.facts with event:=.lease,now:=⟨p,5⟩}}

def waiver (i : Input) (citizen : Bool) : Input :=
  {i with facts:={i.facts with citizen,waived:=true}}

theorem reasons :
    summary (lease 5)=[(1,0,1,4)] ∧ summary (lease 7)=[(1,2,0,5)] ∧
    summary {lease 5 with facts:={(lease 5).facts with event:=.market}}=[(1,0,0,5)] ∧
    summary (waiver (lease 5) true)=[(1,0,1,4)] ∧
    summary (waiver (lease 5) true) .allClaims .start ⟨true,false⟩=[(1,0,0,5)] ∧
    summary (waiver all false)=[(1,0,0,5)] ∧ summary (waiver all true)=[(1,0,1,4)] ∧
    summary (event {all.facts with affectedByK:=false})=[(1,0,0,5)] ∧
    summary (event {all.facts with affectedByK:=false}) .allClaims .start ⟨false,false⟩=[(1,0,1,4)] := by
  repeat' first | apply And.intro | rfl
def part (share : Option Nat) : Input :=
  {all with now:=collateral 9 share, facts:={all.facts with event:=.releasedPart,now:=⟨6,5⟩}}

theorem decrease :
    summary (part (some 4))=[(1,1,0,5)] ∧
    summary (part (some 5))=[(1,0,1,4)] ∧
    summary (part none)=[(1,0,1,4),(1,1,0,5)] ∧
    summary (part (some 6))=[] ∧
    summary {part (some 5) with facts:={(part (some 5)).facts with event:=.lease}}=[] ∧
    summary {part (some 4) with now:=collateral 10}=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Transfer.Collateral.Damage.Trial
