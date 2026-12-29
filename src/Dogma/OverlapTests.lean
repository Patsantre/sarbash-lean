import Dogma.ThreeClaims
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Overdue.Overlap.Trials
open Injury.Selection (Event)
def t : Event := ⟨Overdue.Trials.debt,3,⟨3,0⟩,.missing⟩
def other := {t with id:=4}
def cut : Moment := ⟨4,10⟩
def fine : Fine := ⟨t,.clause 31,.yes,40⟩
def condition (r : Exception) : Clause := ⟨t,.clause 32,.yes,r⟩
def rule (f : Fine) (v : View) (x := (none : Option Clause)) := choices t v x (some f)
def say (n : Nat) (a : Injury.Selection.Phase) (r : Right) : Item Plea :=
  ⟨n,1,⟨3,n⟩,⟨t,5,a,r,⟨3,n⟩,.yes⟩⟩
def filed := say 1 .filed .penalty
def received := say 2 .collected .interest
def alternatives (k xs) := plans t k cut cut xs (some (condition .choose)) (some fine)
def keys : Keys := ⟨10,11,12⟩
def offer (a n k : Nat) : Item Receipt :=
  ⟨n,1,⟨4,n⟩,⟨t,⟨k,4,5,.money 9,a⟩,⟨4,n⟩⟩⟩
def rebates (i p y) :=
  ([offer i 1 10,offer p 2 11,offer y 3 12]).filter fun e => e.what.transfer.units != 0
def gazette : Rates := ⟨Overdue.Trials.home,[Overdue.Trials.rate 7 2 10 2 36500],none⟩
def statement (k s es) (use : PaymentUse := .common) := do
  let [r] := plans t .request cut s [] (some (condition .add)) (some fine) | none
  let v ← fromBook (Overdue.Trials.file 5000) t k cut s es r fine.amount 250 use
    Overdue.Trials.responsible gazette 365 (fun _ => 365)
  return v.report
def trial (x y z) := statement keys cut (rebates x y z)

theorem conflict :
    both .offset 3 7=(3,4) ∧ both .offset 4 1=(4,0) ∧ both .cap 4 1=(1,0) ∧
    both .offset 3 9=(3,6) ∧ both .punitive 3 7=(3,7) ∧
    rule fine .prohibition=[.interest] ∧ rule fine .assumedChoice=[.option] ∧
    rule fine .book=[.penalty] ∧ rule {fine with amount:=0} .book=[.penalty] ∧
    rule {fine with event:=other} .book=[.interest] ∧
    rule {fine with effective:=.no} .book=[.interest] ∧
    Rule.penalty ∈ rule {fine with effective:=.unknown} .book ∧
    Rule.interest ∈ rule {fine with effective:=.unknown} .book ∧
    rule {fine with source:=.law 31} .book=[.openIssue] ∧
    rule fine .book (some (condition .keepInterest))=[.interest] ∧
    rule fine .book (some {condition .add with kind:=.law 32})=[.both] ∧
    rule fine .book (some {condition .add with event:=other})=[.penalty] ∧
    rule fine .book (some (condition .choose))=[.option] := by decide

theorem history :
    alternatives .request [filed,received]=[.penalty] ∧
    alternatives .recovery [filed,received]=[.interest] ∧
    alternatives .recovery [filed]=[.penalty,.interest] ∧
    alternatives .request [{filed with what:={filed.what with event:=other}},received]=[.interest] ∧
    alternatives .request [{filed with what:={filed.what with party:=4}},received]=[.interest] ∧
    alternatives .request [say 1 .intention .penalty,received]=[.interest] ∧
    alternatives .request [filed,filed]=[] := by decide

def duplicated (key : Nat) : Item Receipt :=
  let x := Overdue.Trials.pay 5000
  ⟨x.uid,x.deal,x.time,⟨t,{x.what with forKey:=key},x.time⟩⟩
def withoutRate (b : Book) (r : Rule) :=
  fromBook b t keys cut cut [offer 40 1 11] r 40 250 .earmarked
    Overdue.Trials.responsible {gazette with table:=[]} 365 (fun _ => 365)

theorem sourceBalance :
    let a := fun day n =>
      {Overdue.Trials.file 5000 with payments:=[Overdue.Trials.remittance 5 day 1 n]}
    withoutRate (a 3 5000) .penalty = some ⟨0,0,210⟩ ∧
    withoutRate (a 3 5000) .both = none ∧
    withoutRate (a 2 10000) .penalty = none ∧
    withoutRate (a 2 9999) .penalty = some ⟨0,0,210⟩ ∧
    withoutRate (a 3 10000) .penalty = some ⟨0,0,210⟩ ∧
    withoutRate {a 3 5000 with complete:=3} .penalty = none := by
  repeat' first | apply And.intro | rfl

theorem postings :
    statement keys cut [duplicated 10] = none ∧
    statement keys cut [duplicated 2] = none ∧
    statement keys cut [{duplicated 10 with uid:=18}] = some [0,0,0,0] ∧
    statement keys cut [{duplicated 10 with uid:=18}] .earmarked = some [0,40,60,100] ∧
    final t keys cut cut [offer 40 1 10] .penalty 150 40 250 = some ⟨0,40,210⟩ ∧
    final t keys cut cut [offer 40 1 11] .penalty 150 40 250 = some ⟨0,0,210⟩ ∧
    final t keys cut cut [offer 40 1 11] .interest 150 40 250 = some ⟨150,0,100⟩ ∧
    final t keys cut cut [offer 40 1 10] .both 0 40 250 = some ⟨0,40,210⟩ := by
  repeat' first | apply And.intro | rfl

theorem paid :
    trial 0 0 0=some [150,40,60,250] ∧ trial 210 0 0=some [0,40,0,40] ∧
    trial 211 0 0=some [0,39,0,39] ∧ trial 0 50 0=some [150,0,50,200] ∧
    trial 0 0 120=some [130,0,0,130] ∧ trial 210 50 120=some [0,0,0,0] ∧
    statement keys cut [{offer 210 1 10 with what:={(offer 210 1 10).what with event:=other}}]=
      some [150,40,60,250] ∧
    statement keys cut [{offer 210 1 10 with what:={(offer 210 1 10).what with known:=⟨5,1⟩}}]=
      some [150,40,60,250] ∧
    statement keys ⟨5,1⟩ [{offer 210 1 10 with what:={(offer 210 1 10).what with known:=⟨5,1⟩}}]=
      some [0,40,0,40] ∧
    statement keys cut [offer 210 1 2]=some [150,40,60,250] ∧
    statement ⟨10,10,12⟩ cut (rebates 210 0 0)=none ∧
    statement keys cut [offer 210 1 10,offer 210 1 10]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Overlap.Trials
