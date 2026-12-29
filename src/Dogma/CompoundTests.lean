import Dogma.ReviewRate
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Overdue.Compound.Trials
def both : Terms := ⟨.no,.yes,.yes,.yes⟩
def personal := {both with creditor:=Evidence.no}
def pending := {both with debtor:=Evidence.unknown}
def law := {personal with law:=Evidence.yes,stipulation:=.no}
def period (n r : Nat) (endDue := true) (responsible := true) (paid := 0) : Period :=
  ⟨n,r,endDue,responsible,paid⟩
def first := period 100 1000
def two := [first,first]
def third := [first,first,first]
def amended := [period 100 2000,period 100 2000]
def status : Nat → Evidence | 0 => .no | 1 => .yes | 2 => .unknown | _ => .conflict
def flag : Evidence → Nat | .no => 0 | .yes => 1 | .unknown => 2 | .conflict => 3
def asList (e : Evidence) (x : State) := [flag e,x.earned,x.unpaid]
def choices (g : Terms) (xs : List Period) :=
  ((possibilities g xs).map (asList (permitted g))).eraseDups
def series (due paid : Nat) := do
  let a ← Overdue.Trials.daily 0 3
  let b ← Overdue.Trials.daily 0 4
  let z ← scale 365 (fun _ => 365) Overdue.Trials.historical 3
  let w ← scale 365 (fun _ => 365) Overdue.Trials.historical 4
  if z%365 != 0 || w%365 != 0 then none else
    let incoming := Overlap.Trials.offer paid 1 10
    let e := {incoming with time:=⟨3,1⟩,what:={incoming.what with known:=⟨3,1⟩}}
    let n := Overlap.credits Overlap.Trials.t Overlap.Trials.keys ⟨3,3⟩ ⟨4,4⟩ [e]
    return [period a (z/365) (due==3) true n.interest,period b (w/365) (due==4)]
def trial (applies business due paid : Nat) := do
  let ps ← series due paid
  return choices {both with stipulation:=status applies,debtor:=status business} ps

theorem contrast :
    permitted both=.yes ∧ permitted personal=.no ∧ permitted law=.yes ∧
    permitted {both with stipulation:=.no}=.no ∧
    permitted {both with creditor:=.no,debtor:=.unknown}=.no ∧
    permitted {both with creditor:=.conflict}=.conflict ∧
    Interest.Compound.effect .contract Interest.Compound.deposit=.exception ∧
    choices personal two=[[0,20,20]] ∧ choices both two=[[1,21,21]] ∧
    choices pending two=[[2,20,20],[2,21,21]] ∧
    choices pending third=[[2,30,30],[2,33,33]] ∧
    (step false (run true two) first).earned=31 ∧
    (step true (run false two) first).earned=32 ∧
    choices both [{first with mature:=false},first]=[[1,20,20]] ∧
    choices both [first,{first with answerable:=false}]=[[1,20,20]] ∧
    choices both [{first with interestPaid:=10},first]=[[1,20,10]] ∧
    choices both [{first with interestPaid:=5},first]=[[1,21,16]] ∧
    choices both [first,period 0 1000]=[[1,11,11]] ∧
    choices both amended=[[1,44,44]] := by
  repeat' first | apply And.intro | rfl
theorem old :
    trial 1 1 3 0=some [[1,201,201]] ∧ trial 1 2 3 0=some [[2,200,200],[2,201,201]] ∧
    trial 0 2 3 0=some [[0,200,200]] ∧ trial 1 2 4 0=some [[2,200,200]] ∧
    trial 1 2 3 100=some [[2,200,100]] := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Compound.Trials

namespace Dogma.Overdue.Review.Trials
open Overlap.Trials (t other cut)
def seen : Moment := ⟨5,10⟩
def request : Application := ⟨t,cut,4,⟨4,7⟩⟩
def decree (x : Nat) : Review := ⟨t,cut,⟨5,2⟩,some request,true,x⟩
def plain : Bill := ⟨t,cut,⟨true,9,5,5,0⟩⟩
def lowerRate : Bill := {plain with bill:={plain.bill with agreedTotal:=3}}
def legal : Bill := {plain with bill:={plain.bill with byAgreement:=false}}
def look (a s j) := evaluate .quotation a s .unresolved j
def changed : Bill :=
  let f := fun b => (Compound.run b Compound.Trials.two).earned
  ⟨t,cut,⟨true,(Compound.run true Compound.Trials.amended).earned,f false,f true,0⟩⟩
def assess (a policy n) := evaluate .quotation a seen policy (decree n)
def shorter : Bill := {changed with bill:={changed.bill with adjusted:=10}}

theorem boundaries :
    look plain seen (decree 4)=.below 5 ∧ look plain seen (decree 5)=.award 5 ∧
    look plain seen (decree 7)=.award 7 ∧ look plain seen (decree 9)=.award 9 ∧
    look plain seen (decree 10)=.invalid ∧ look plain cut (decree 5)=.award 9 ∧
    look plain seen {decree 5 with motion:=none}=.invalid ∧
    look plain seen {decree 9 with motion:=none}=.award 9 ∧
    look plain seen {decree 5 with manifest:=false}=.invalid ∧
    look plain seen {decree 5 with motion:=some {request with applicant:=5}}=.invalid ∧
    look plain seen {decree 5 with motion:=some {request with event:=other}}=.invalid ∧
    look plain seen {decree 5 with motion:=some {request with filed:=seen}}=.invalid ∧
    look plain seen {decree 5 with untilDate:=⟨4,9⟩}=.invalid ∧
    look lowerRate seen (decree 3)=.award 3 ∧ look lowerRate seen (decree 5)=.invalid ∧
    look legal seen (decree 5)=.invalid ∧
    evaluate .analogy legal seen .simple (decree 5)=.award 5 ∧
    assess changed .simple 20=.award 20 ∧ assess changed .keepMethod 20=.below 21 ∧
    assess changed .unresolved 20=.pending ∧ assess shorter .simple 10=.below 20 ∧
    assess shorter .keepMethod 10=.award 10 ∧
    assess {shorter with bill:={shorter.bill with untouched:=20}} .keepMethod 10=.below 20 := by
  repeat' first | apply And.intro | rfl

def report (l h : Nat) : Ruling → List Nat
  | .award n => [l,h,1,n]
  | .below _ => [l,h,2,0]
  | .invalid => [l,h,3,0]
  | .pending => [l,h,4,0]
  | .belowBoth _ _ => [l,h,5,0]
def trial (s x motion paid : Nat) := do
  let l ← Overdue.Trials.gross paid
  let b : Special := ⟨.agreement,t.obligation,3,4,3,.yes,73000⟩
  let selected := selection t.obligation 4 (some b) Overdue.Trials.historical
  let h ← price (Overdue.Trials.daily paid) selected 3 2 365 (fun _ => 365)
  let a := {plain with bill:=⟨true,h,l,l,0⟩}
  let j := {decree x with motion:=if motion=1 then some request else none}
  return report l h (look a ⟨s,10⟩ j)

theorem old :
    trial 4 199 1 0=some [200,400,1,400] ∧ trial 5 199 1 0=some [200,400,2,0] ∧
    trial 5 200 1 0=some [200,400,1,200] ∧ trial 5 199 0 0=some [200,400,3,0] ∧
    trial 5 400 1 5000=some [150,300,3,0] := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Review.Trials
