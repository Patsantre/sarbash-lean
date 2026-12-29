import Dogma.RankReport
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Rank.Series.Banks

def deposit (id k n : Nat) : Entry :=
  ⟨{received with uid:=id,time:=⟨5,k⟩,what:={received.what with units:=n}},none⟩
def transfer (id k n i : Nat) : Entry := ⟨send id k n,some i⟩
def first := deposit 1 1 20
def second := deposit 4 2 20
def once := transfer 5 3 20 1
def list := [first,second,once]
def cut : Moment := ⟨5,8⟩
def view (xs : List Entry) (v := Measure.account) (c := pact) (t := cut) :=
  (result v c xs t).map fun z =>
    (z.ledger.juniorOpen,z.ledger.toForward,z.ledger.seniorOpen,
      z.successor.map Bond.units,z.transferable,z.feasible)

theorem two :
    jointly pact first.cash [once.cash] cut=some (⟨30,0,40,20⟩,40) ∧
    jointly pact second.cash [once.cash] cut=some (⟨30,0,40,20⟩,40) ∧
    view list=some (10,10,40,some 20,10,some 30) ∧
    view list .payment=some (10,20,40,some 20,20,some 20) ∧
    view list .account pact ⟨5,2⟩=some (10,30,60,none,30,some 30) ∧
    view (list++[transfer 6 4 10 4])=some (10,0,30,some 30,0,some 30) ∧
    view (list++[transfer 6 4 20 4])=none ∧
    view (list++[transfer 6 4 20 4]) .payment=some (10,0,20,some 40,0,some 20) ∧
    view (list++[transfer 6 4 1 1])=none ∧
    view (list++[transfer 5 4 1 4])=none ∧
    view [first,second,{once with fromReceipt:=none}]=none ∧
    view [first,second,{once with fromReceipt:=some 4}]=none ∧
    view [first,second,{once with fromReceipt:=some 4}] .payment=
      some (10,20,40,some 20,20,some 20) := by
  repeat' first | apply And.intro | rfl

theorem schedule :
    view [first,transfer 5 2 7 1,transfer 6 3 13 1]=some (30,0,40,some 20,0,some 40) ∧
    view [first,transfer 5 2 7 4,deposit 4 3 20]=none ∧
    view [first,transfer 5 1 7 1]=none ∧
    view [first,transfer 5 2 7 1,transfer 6 3 14 1]=none ∧
    view [first,deposit 2 2 31]=none ∧
    view [first,{once with cash:={once.cash with what:={once.cash.what with recipient:=31}}}]=none ∧
    view [first,{once with cash:={once.cash with deal:=2}}]=none ∧
    view [first,{once with cash:={once.cash with what:={once.cash.what with object:=.money 2}}}]=none := by
  repeat' first | apply And.intro | rfl

def half := {pact with terms:=.fraction 1 2}
def twoOnes := [deposit 1 1 1,deposit 4 2 1,transfer 5 3 1 4]
theorem round :
    view twoOnes .account half=some (48,0,59,some 1,0,some 59) ∧
    view twoOnes .payment half=none ∧
    view [deposit 1 1 1,deposit 4 2 1] .payment half=some (48,0,60,none,0,some 60) := by
  repeat' first | apply And.intro | rfl

theorem shortfall :
    quoted (short 0)=true ∧ forbidden (short 0) ask=false ∧
    transferRequired (short 0) first.cash=false ∧ view [first] .account (short 0)=none ∧
    view [first,transfer 5 2 10 1] .account (short 10)=some (30,10,0,some 10,0,none) ∧
    view [first,transfer 5 2 11 1] .account (short 10)=none ∧
    blocks .account (short 10) [] cut ask=some true ∧
    blocks .account (short 10) [first] cut ask=some false ∧
    blocks .account pact [first] cut ask=some true ∧
    blocks .account pact [first,second] cut ask=some false ∧
    blocks .payment pact [first,second] cut ask=some true := by
  repeat' first | apply And.intro | rfl
end Dogma.Rank.Series.Banks
