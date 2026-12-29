import Dogma.ActiveBalance
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Plural.Active.Balance.Examples
open Trials

def before (n : Nat) : Tape := ⟨[ask20 4],[wire 3 21 n 9 1]⟩
def simultaneous (l : Letter) : Tape := ⟨[l],[wire 3 21 100 10 5]⟩
def ask (r : Tape) (p := 20) (t := day 10) (a := base) := check .fixed .all a r t p

theorem remain :
    filed base (before 100) (day 10) 20 = true ∧ ask (before 100) = some .closed ∧
    ask (before 100) 21 = some .closed ∧ ask (before 100) 22 = none ∧
    ask (before 40) 20 ⟨10,3⟩ = some (.ready 60 false .choice) ∧
    ask (before 40) 20 ⟨10,4⟩ = some (.ready 60 true (.only 20)) ∧
    ask (before 40) 21 = some (.ready 60 false (.only 20)) ∧
    ask ⟨[],[]⟩ 20 (day 4) = some (.deferred 100) ∧
    ask ⟨[],[]⟩ 20 ⟨5,0⟩ = some (.ready 100 false .choice) ∧
    ask (before 40) 20 (day 10) (delay [20]) = some (.deferred 60) ∧
    ask (before 40) 21 (day 10) (delay [20]) = some (.ready 60 false .choice) := by decide

theorem clash :
    ask (simultaneous (ask20 5)) = none ∧
    ask (simultaneous {ask20 5 with deal:=18,uid:=3}) = some .closed ∧
    ask (simultaneous {ask20 5 with what:=⟨8,20,10⟩}) = some .closed ∧
    ask (simultaneous (paper 1 22 10 5)) = some .closed ∧
    ask (simultaneous (ask20 6)) = some .closed ∧
    ask (simultaneous (ask20 4)) = some (.ready 100 true (.only 20)) ∧
    check .acceptance .all base (simultaneous (ask20 4)) (day 10) 21 = some .closed ∧
    ask ⟨[ask20 5],[wire 2 21 100 9 1,wire 3 21 10 10 5]⟩ = some .closed ∧
    ask ⟨[ask20 5],[wire 2 21 40 9 1,wire 3 21 60 10 5]⟩ = none ∧
    ask ⟨[],[wire 2 21 40 9 1,wire 2 21 60 11 5]⟩ = some (.ready 60 false .choice) := by decide

def contract (xs : Table) := settlement .agreedOnly .fixed 21 (banks 100)
    ⟨[],[wire 1 21 100 10 1]⟩ (day 10) [] (.written xs)
def drawing (xs : Table) (q : Nat) := Forms.fromReceipt .agreedOnly .fixed 21 q (banks 100)
    ⟨[],[wire 1 21 100 10 1]⟩ (day 10) (day 11) [] (.written xs) [wire 2 20 10 11 1 21]

theorem named :
    contract [(20,30),(21,50),(22,20)] = some [(20,30),(22,20)] ∧
    contract [(22,20),(21,50),(20,30)] = some [(20,30),(22,20)] ∧
    contract [(21,50),(20,30),(22,20)] = some [(20,30),(22,20)] ∧
    drawing [(22,20),(21,50),(20,30)] 20 = some ⟨10,20,0⟩ ∧
    drawing [(22,20),(21,50),(20,30)] 22 = some ⟨0,20,0⟩ ∧
    contract [(20,30),(20,50),(22,20)] = none ∧ contract [(20,30),(21,70)] = none ∧
    contract [(22,20),(21,50),(20,30),(29,0)] = none ∧
    contract [(20,30),(21,40),(22,20)] = none ∧
    shares .stakes (.written [(22,60),(21,150),(20,90)]) = some [(21,150),(22,60)] := by decide

def debtOfGoods (whole : Bool) :=
  {goods with debt:={goods.debt with holders:={agreed:=true,indivisible:=whole}}}
def delivered : Tape := ⟨[],[wire 1 20 100 10 1 10 (.thing 7)]⟩
theorem noncash :
    ask delivered 21 (day 10) (debtOfGoods true) = some .closed ∧
    settlement .agreedOnly .fixed 20 (debtOfGoods true) delivered (day 10) [] .absent = none ∧
    settlement .agreedOnly .fixed 20 (debtOfGoods false) delivered (day 10) [] .absent = none ∧
    settlement .agreedOnly .fixed 20 base ⟨[],[wire 1 20 100 10 1]⟩ (day 10) [] .absent =
      some [(21,50)] := by decide


def declared (n : Nat) :=
  let a := banks 100
  {a with debt:={a.debt with terms:=some ⟨7,17,.payers,[(10,n)],.law,true⟩}}

def competing : Tape := ⟨[ask20 2,ask21 3],[wire 3 20 100 10 4]⟩
def portions : Arrangement := .written [(20,30),(21,50),(22,20)]

theorem incorrectFace :
    let r := simultaneous (ask20 4)
    ask r 20 (day 10) (declared 99)=none ∧
    ask r 20 (day 10) (declared 100)=some (.ready 100 true (.only 20)) ∧
    settlement .agreedOnly .fixed 21 (declared 99) r (day 10) [] portions=none ∧
    settlement .agreedOnly .fixed 21 (declared 100) r (day 10) [] portions=none ∧
    ask (simultaneous (ask20 6)) 20 (day 10) (declared 100)=some .closed := by decide

theorem samePriority :
    let a := banks 100
    let receipt := fun priority => Forms.fromReceipt .agreedOnly .fixed 20 21 a
      competing (day 10) (day 11) [] portions [wire 4 21 10 11 1 20] priority
    check .fixed .first a competing (day 10) 21=some .closed ∧
    settlement .agreedOnly .fixed 20 a competing (day 10) [] portions .first=
      some [(21,50),(22,20)] ∧
    settlement .agreedOnly .fixed 20 a competing (day 10) [] portions .all=none ∧
    receipt .first=some ⟨10,40,0⟩ ∧ receipt .all=none := by decide

end Dogma.Plural.Active.Balance.Examples
