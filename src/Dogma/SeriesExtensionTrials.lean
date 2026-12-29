import Dogma.SeriesExtensionSound
import Dogma.SeriesElectionTrials
set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 24000000
namespace Dogma.Repeat.Slice.Resolution.Next.Check
open Life Life.Ledger Revision Integrated Comparison Common Series Series.Dates
open Pair.Trials Series.Tests Resolution.Checks

def form (ids : List Nat) (v := ElectionRule.paymentsOnly) : Series.File :=
  {agenda ids .together with plan:={route.plan with election:=v}}

def one (n : Nat) (o : Option Path) (p : Path) : Resolution.Request :=
  let r := history n [tick 4 (.paid 4 1 2 n)] []
  let offers := o.toList.map fun x => ProposalCheck.Offer.mk 4 .excess x
  let i := {r with base:={r.base with offers:=offers}}
  ⟨⟨i,form [4],offers.map (fun w => ⟨w,1⟩),1⟩,.costsOnly,Slice.Trial.plain,.any,some p⟩

def two (conflict : Bool) (p : Path) (night := 1) (v := ElectionRule.paymentsOnly) :
    Resolution.Request :=
  let r := history 2 owing []
  let s := r.base.story
  let offers : List ProposalCheck.Offer :=
    if conflict then [⟨4,.excess,.repeatRegress⟩,⟨5,.excess,.refund⟩] else []
  let i := {r with base:={r.base with offers:=offers,story:={s with through:=some night,raw:={s.raw with asOf:=night}}}}
  ⟨⟨i,form [4,5] v,offers.map (fun w => ⟨w,night⟩),1⟩,.costsOnly,Slice.Trial.plain,.any,some p⟩

def cash (id k : Nat) (p : Path) (n := 1) : Next.Transfer :=
  ⟨id,id,(tick 4 .opened).debt,if p=.refund then 1 else 2,4,2,n,k,p⟩
def direct := cash 5 4 .refund
def regres := cash 5 4 .repeatRegress
def both (p : Path) (night := 1) : Batch := ⟨night,[cash 6 4 p,cash 7 5 p]⟩

inductive Outcome where
  | noRead | noRoute | mismatch | bad | next | changed | noStory
  | yes (n : Nat)
  deriving DecidableEq, Repr
def step (q : Resolution.Request) (b : Batch) :=
  match Public.tryRepayment q b with
  | .error (.earlier .incompatible) => Outcome.mismatch
  | .error (.earlier .noUniform) => .noRoute
  | .error (.earlier _) => .noRead
  | .error .entries => .bad
  | .error (.later _) => .next
  | .error .changedAllocation => .changed
  | .error .noContinuation => .noStory
  | .ok v => .yes v.histories.length

def incompatible (q : Resolution.Request) (b : Batch) (k : Nat) :=
  match Integrated.evaluate (appended q b).atDays.source strict with
  | .error (.history (.primary (.recovery i .incompatible))) => i==k
  | _ => false

def test (p : Path) (conflict : Bool) (d : Nat := 1) (u : Nat := 1) :=
  let q := two conflict p d
  let b : Batch := ⟨u,[cash 6 (if p=.refund then 4 else 5) p]⟩
  (classify q,incompatible q b 6,step q b)

def alone := one 1 none .refund
def half := one 2 none .refund
def rest := appended half ⟨1,[direct]⟩
def wrong (x : Next.Transfer) := step alone ⟨1,[x]⟩
def unknown :=
  let q := one 1 none .repeatRegress
  let i := q.atDays
  let f := {i.file with costs:=[⟨4,.unknown,false⟩],plan:={i.file.plan with notice:=Dogma.Pilot.cause}}
  {q with atDays:={i with file:=f}}

def choices (q : Resolution.Request) :=
  (Public.singlePlan q).toOption.map fun u => (u.result.readings.length,u.schedules.length)
def outcome (q : Resolution.Request) (b : Batch) :=
  (Public.tryRepayment q b).toOption.map fun r => r.histories.map fun t =>
    t.2.map fun page => (page.1,page.2.course.map fun e =>
      (origin e,e.history.actual.paid,e.history.e.claim.limit-e.history.actual.paid))

theorem contrary :
    classify (one 1 (some .repeatRegress) .refund)=.accepted 1 1 ∧
    incompatible (one 1 (some .repeatRegress) .refund) ⟨1,[direct]⟩ 5=true ∧
    step (one 1 (some .repeatRegress) .refund) ⟨1,[direct]⟩=.mismatch ∧
    step (one 1 (some .repeatRegress) .repeatRegress) ⟨1,[regres]⟩=.yes 1 ∧
    step alone ⟨1,[direct]⟩=.yes 1 ∧
    choices unknown=some (2,1) ∧ step unknown ⟨1,[regres]⟩=.yes 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem opposite :
    test .refund true=(.accepted 1 2,true,.mismatch) ∧
    test .repeatRegress true=(.accepted 1 2,true,.mismatch) ∧
    test .refund false=(.accepted 1 2,false,.yes 1) ∧
    test .repeatRegress false=(.accepted 1 2,false,.yes 1) ∧
    test .refund true 2 3=(.accepted 1 2,true,.mismatch) ∧
    test .repeatRegress true 2 3=(.accepted 1 2,true,.mismatch) ∧
    test .refund false 2 3=(.accepted 1 2,false,.yes 1) ∧
    test .repeatRegress false 2 3=(.accepted 1 2,false,.yes 1) ∧
    step (two true .refund 1 .recorded) (both .refund)=.noRead :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem partialReceipts :
    outcome half ⟨1,[direct]⟩=some [[(1,[(4,1,1)])]] ∧
    outcome rest ⟨3,[cash 6 4 .refund]⟩=some [[(1,[(4,1,1)]),(2,[(4,1,1)]),(3,[(4,2,0)])]] ∧
    step rest ⟨3,[cash 6 4 .refund 2]⟩=.next ∧
    step {rest with uniform:=some .repeatRegress} ⟨3,[cash 6 4 .repeatRegress]⟩=.noRead ∧
    step half ⟨1,[cash 5 4 .refund,cash 6 4 .refund]⟩=.yes 1 ∧
    step (two false .refund) (both .refund)=.yes 1 ∧
    step (two false .refund) (both .refund 3)=.yes 1 ∧
    step (two false .refund) ⟨1,[cash 6 4 .refund,cash 6 5 .refund]⟩=.next :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem rejected :
    wrong {direct with payer:=2}=.next ∧ wrong {direct with id:=4}=.bad ∧
    wrong {direct with recipient:=3}=.next ∧ wrong {direct with debt:=16}=.next ∧
    wrong {direct with debtor:=3}=.next ∧ wrong {direct with source:=3}=.bad ∧
    wrong {direct with order:=1}=.bad ∧ wrong {direct with amount:=2}=.next ∧
    wrong {direct with amount:=0}=.bad ∧ step alone ⟨1,[]⟩=.bad ∧
    step {alone with uniform:=none} ⟨1,[direct]⟩=.noRoute :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Dogma.Repeat.Slice.Resolution.Next.Check
