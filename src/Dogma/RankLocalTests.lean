import Dogma.RankLocalPath


set_option autoImplicit false

namespace Dogma.Rank.Local.Tests
open Series (Entry Measure)
open Series.Banks (deposit transfer first second once list cut twoOnes)
open Order (version marks line)
open Order.Pool (Proposal Marks accepted)

def eight : Pact := {pact with senior:={pact.senior with deal:=3,key:=8}}
def seven := {eight with senior:={eight.senior with key:=7}}
def same := {eight with senior:={eight.senior with deal:=2}}
def signs (c : Pact) := marks c (version c)
def bothTexts (c : Pact) := signs c ++ marks c (line c)
def plan (c : Pact) : Proposal := ⟨22,10,1,40,[(c.senior,30),(c.junior,10)],false⟩
def support (p : Proposal) : Marks := [(20,p),(30,p)]
def intent (pos : Nat) : Item Pursuit := ⟨9,2,⟨5,pos⟩,ask⟩
def cash := deposit 1 1 40
def part := transfer 2 2 12 1
def rest := transfer 3 3 18 1
def history := [cash,part,rest]
def title8 (n : Nat) : Bond := ⟨8,3,22,.assignment,10,30,.doAct,.money 1,n⟩
def test (es : List Entry) (c := eight) (v := Measure.account) (t := cut)
    (a : Option (Item Pursuit) := none) :=
  run v c (signs c) (confirmed es) t a

theorem discrepancy :
    accepted (plan eight) (support (plan eight)) = true ∧
    Order.complete eight (bothTexts eight) = true ∧
    Rank.compatible eight = false ∧ Order.approve eight (bothTexts eight) = false ∧
    Rank.transferRequired eight received = false ∧
    Rank.distribute eight received [fstTransfer,nextTransfer] cut = none ∧
    Series.Movement.review .account eight history cut none = none ∧
    Order.approve seven (bothTexts seven) = true ∧
    Rank.transferRequired seven received = true ∧
    Rank.distribute seven received [fstTransfer,nextTransfer] cut = some ⟨10,0,30,30⟩ ∧
    compatible eight = true ∧ approve eight (bothTexts eight) = true ∧
    transferRequired eight received = true ∧
    distribute eight received [fstTransfer,nextTransfer] cut = some ⟨10,0,30,30⟩ := by
  repeat' first | apply And.intro | rfl

theorem documents :
    approve eight (marks eight (line eight)) = false ∧
    Order.complete eight (signs eight) = false ∧
    approve eight [(20,version eight)] = false ∧
    approve eight [(30,version eight)] = false ∧
    approve seven (signs eight) = false ∧
    approve {eight with serial:=21} (signs eight) = false ∧
    approve {eight with terms:=.fraction 3 4} (signs eight) = false ∧
    approve {eight with senior:={eight.senior with units:=59}} (signs eight) = false ∧
    approve {eight with senior:={eight.senior with deal:=4}} (signs eight) = false ∧
    accepted (plan seven) (support (plan eight)) = false ∧
    accepted {(plan eight) with queue:=true} (support {(plan eight) with queue:=true}) = false ∧
    run .account eight (marks eight (line eight)) (confirmed history) cut none = none ∧
    run .account eight (signs seven) (confirmed history) cut none = none := by
  repeat' first | apply And.intro | rfl

def enabled (c : Pact) := approve c (signs c)

theorem safeguards :
    compatible same = false ∧ enabled same = false ∧
    Order.complete same (bothTexts same) = false ∧
    accepted (plan same) (support (plan same)) = false ∧ test history same = none ∧
    enabled {eight with juniorAssent:=false} = false ∧
    enabled {eight with seniorAssent:=false} = false ∧
    enabled {eight with senior:={eight.senior with debtor:=11}} = false ∧
    enabled {eight with junior:={eight.junior with creditor:=10}} = false ∧
    enabled {eight with senior:={eight.senior with creditor:=10}} = false ∧
    enabled {eight with senior:={eight.senior with creditor:=30}} = false ∧
    enabled {eight with junior:={eight.junior with conduct:=.abstain}} = false ∧
    enabled {eight with senior:={eight.senior with conduct:=.abstain}} = false ∧
    enabled {eight with terms:=.fraction 1 0} = false ∧
    enabled {eight with terms:=.fraction 3 2} = false ∧
    compatible {eight with senior:={eight.senior with object:=.money 2}} = true ∧
    enabled {eight with senior:={eight.senior with object:=.money 2}} = false ∧
    bound eight 10 = false ∧ bound eight 31 = false ∧
    bound eight 20 = true ∧ bound eight 30 = true := by
  repeat' first | apply And.intro | rfl

theorem states :
    test history eight .account ⟨5,1⟩ = some (⟨⟨10,30,60,0⟩,30,some 30,none⟩,false) ∧
    test history eight .account ⟨5,2⟩ = some (⟨⟨10,18,48,12⟩,18,some 30,some (title8 12)⟩,false) ∧
    test history = some (⟨⟨10,0,30,30⟩,0,some 30,some (title8 30)⟩,false) ∧
    test history seven = some (⟨⟨10,0,30,30⟩,0,some 30,some {(title8 30) with key:=7}⟩,false) ∧
    test history pact = Series.Movement.review .account pact history cut none ∧
    test history pact = some (⟨⟨10,0,30,30⟩,0,some 30,some {(title8 30) with deal:=2,key:=7}⟩,false) ∧
    test history eight .payment = test history ∧
    test history {eight with knows:=false} = test history ∧
    test history {eight with debtorAssent:=true} = none := by
  repeat' first | apply And.intro | rfl


theorem witness :
    Decision .account eight (bothTexts eight) (confirmed history) cut (some (intent 0))
      ⟨⟨10,0,30,30⟩,0,some 30,some (title8 30)⟩ true ∧
    Decision .account eight (signs eight) (confirmed list) cut none
      ⟨⟨10,10,40,20⟩,10,some 30,some (title8 20)⟩ false ∧
    Decision .payment eight (signs eight) (confirmed list) cut none
      ⟨⟨10,20,40,20⟩,20,some 20,some (title8 20)⟩ false :=
  ⟨(run_iff ..).mp rfl,(run_iff ..).mp rfl,(run_iff ..).mp rfl⟩

def withAction (a : Item Pursuit) (es := history) (v := Measure.account) (t := cut) :=
  test es eight v t (some a)

theorem requests :
    request eight (intent 0) = true ∧ request eight {(intent 0) with deal:=3} = false ∧
    withAction (intent 0) [] = some (⟨⟨50,0,60,0⟩,0,some 60,none⟩,true) ∧
    withAction (intent 0) = some (⟨⟨10,0,30,30⟩,0,some 30,some (title8 30)⟩,true) ∧
    withAction {(intent 0) with what:={ask with actingThrough:=none}} = withAction (intent 0) ∧
    withAction {(intent 0) with deal:=3} = test history ∧
    withAction {(intent 0) with what:={ask with underKey:=7}} = test history ∧
    withAction {(intent 0) with what:={ask with initiator:=31}} = test history ∧
    withAction {(intent 0) with what:={ask with requestedFrom:=11}} = test history ∧
    withAction {(intent 0) with what:={ask with keep:=0}} = test history ∧
    withAction (intent 4) = test history ∧ withAction (intent 2) [cash] = test [cash] ∧
    withAction (intent 4) list .payment =
      some (⟨⟨10,20,40,20⟩,20,some 20,some (title8 20)⟩,true) ∧
    withAction (intent 4) list .account = test list ∧
    withAction (intent 1) = none ∧ withAction {(intent 0) with uid:=2} = none ∧
    withAction {(intent 0) with uid:=2} history .account ⟨5,1⟩ =
      some (⟨⟨10,30,60,0⟩,30,some 30,none⟩,true) ∧
    withAction (intent 9) = test history := by
  repeat' first | apply And.intro | rfl

def high (n : Nat) := {eight with senior:={eight.senior with units:=n}}
def low (n : Nat) := {eight with junior:={eight.junior with units:=n}}
def last29 := transfer 2 2 29 1
def half := {eight with terms:=.fraction 1 2}

theorem limits :
    test [cash,last29] (high 29) = some (⟨⟨10,1,0,29⟩,0,none,some (title8 29)⟩,false) ∧
    test [cash,last29] (high 30) = some (⟨⟨10,1,1,29⟩,1,some 0,some (title8 29)⟩,false) ∧
    jointly (high 29) received [last29.cash] cut = none ∧
    jointly (high 30) received [last29.cash] cut = some (⟨10,1,1,29⟩,0) ∧
    test history (high 29) = none ∧ test [cash,transfer 2 2 31 1] = none ∧
    test [cash,deposit 2 2 11] = none ∧ test [cash] (low 39) = none ∧
    test [cash] (low 40) = some (⟨⟨0,30,60,0⟩,30,some 30,none⟩,false) ∧
    test [cash] (high 0) = none ∧ test [] (low 0) = none ∧
    transferRequired (high 0) received = false ∧ forbidden (high 0) ask = false ∧
    blocks .account (high 20) [first] cut ask = some false ∧
    blocks .payment (low 20) [first] cut ask = some false ∧
    blocks .account eight [first] cut ask = some true ∧
    blocks .account eight [cash] cut ask = some false ∧
    blocks .payment eight [cash] cut ask = some true ∧
    test [cash] {eight with terms:=.priority 0} = some (⟨⟨10,0,60,0⟩,0,some 60,none⟩,false) ∧
    test [cash] {eight with terms:=.fraction 3 4} =
      some (⟨⟨10,30,60,0⟩,30,some 30,none⟩,false) := by
  repeat' first | apply And.intro | rfl

theorem series :
    test list = some (⟨⟨10,10,40,20⟩,10,some 30,some (title8 20)⟩,false) ∧
    test list eight .payment = some (⟨⟨10,20,40,20⟩,20,some 20,some (title8 20)⟩,false) ∧
    test (list ++ [transfer 6 4 10 4]) = test history ∧
    test (list ++ [transfer 6 4 20 4]) = none ∧
    test (list ++ [transfer 6 4 20 4]) eight .payment =
      some (⟨⟨10,0,20,40⟩,0,some 20,some (title8 40)⟩,false) ∧
    test twoOnes half = some (⟨⟨48,0,59,1⟩,0,some 59,some (title8 1)⟩,false) ∧
    test twoOnes half .payment = none ∧
    test [deposit 1 1 1,deposit 4 2 1] half .payment =
      some (⟨⟨48,0,60,0⟩,0,some 60,none⟩,false) := by
  repeat' first | apply And.intro | rfl

def performance (ok : Bool) : Quality.Event := ⟨received,7,ok⟩
def check (ok : Bool) (pos : Nat) :=
  assess (low 40) ⟨5,pos⟩ [⟨.term,7⟩] .alternative (performance ok) [fstTransfer] cut
def paid (xs : List Row) (a : Option (Item Pursuit) := none) :=
  run .account eight (signs eight) xs cut a

theorem offers :
    (check false 1).1.conforms = true ∧ (check false 1).1.finished = false ∧
    (check false 1).2 = none ∧ (check true 1).1.finished = true ∧
    (check true 1).2 = some ⟨0,18,48,12⟩ ∧
    (check true 0).1.finished = false ∧ (check true 0).2 = (check true 1).2 ∧
    paid [row (performance false) none] = test [] ∧
    paid [row (performance true) none] = test [cash] ∧
    paid [⟨cash,true⟩,⟨part,false⟩] = test [cash] ∧
    paid [⟨cash,false⟩,⟨part,true⟩] = none ∧
    paid [⟨cash,false⟩,⟨part,false⟩] (some (intent 0)) = withAction (intent 0) [] ∧
    paid [⟨cash,false⟩,⟨part,false⟩] (some (intent 1)) = none ∧
    paid [⟨part,false⟩,⟨cash,true⟩] = none ∧
    paid [⟨cash,true⟩,⟨{part with cash:={part.cash with uid:=1}},false⟩] = none := by
  repeat' first | apply And.intro | rfl

def seniorPay (n pos : Nat) (deal := 3) (id := 8) : Item Delivery :=
  ⟨5,deal,⟨5,pos⟩,⟨id,10,20,.money 1,n⟩⟩

def complies (assent known : Bool) (before after : List (Item Delivery))
    (ok := true) (floor := 30) :=
  obeys {(low 40) with debtorAssent:=assent,knows:=known}
    floor ⟨5,1⟩ [⟨.term,7⟩] .alternative before (performance ok) after

theorem debtor :
    complies false true [] [] = some true ∧ complies false false [] [] = some true ∧
    complies true true [] [] = some false ∧ complies true false [] [] = some false ∧
    complies true true [seniorPay 29 0] [] = some false ∧
    complies true true [seniorPay 30 0] [] = some true ∧
    complies true true [seniorPay 30 0 2] [] = some false ∧
    complies true true [seniorPay 30 0 3 7] [] = some false ∧
    complies true true [seniorPay 30 0] [] false = some false ∧
    complies true true [seniorPay 30 0] [] true 29 = none ∧
    complies true true [] [seniorPay 30 2] = some false ∧
    complies true true [seniorPay 30 1] [] = none ∧
    complies true true [{received with uid:=4,time:=⟨5,0⟩}] [] = none ∧
    distribute {eight with debtorAssent:=true} received [] cut = none := by
  repeat' first | apply And.intro | rfl

def stray := {fstTransfer with deal:=3}
def strayRow : Entry := ⟨{stray with uid:=4,time:=⟨5,4⟩},some 1⟩
def stranger := {fstTransfer with what:={fstTransfer.what with recipient:=31}}

theorem foreign :
    distribute eight received [stray] cut = some ⟨10,30,60,0⟩ ∧
    distribute eight received [stranger] cut = some ⟨10,30,60,0⟩ ∧
    distribute eight received [stray,nextTransfer] cut = some ⟨10,12,42,18⟩ ∧
    distribute eight received [nextTransfer,stray] cut = none ∧
    distribute eight received [stray,fstTransfer] cut = none ∧
    test [cash,⟨stray,some 1⟩] = none ∧ test [cash,⟨stranger,some 1⟩] = none ∧
    test [⟨{received with deal:=3},none⟩] = none ∧
    test [⟨{received with what:={received.what with forKey:=7}},none⟩] = none ∧
    test [⟨{received with what:={received.what with giver:=11}},none⟩] = none ∧
    test [cash,⟨{fstTransfer with what:={fstTransfer.what with object:=.money 2}},some 1⟩] = none ∧
    test [cash,⟨{fstTransfer with what:={fstTransfer.what with forKey:=8}},some 1⟩] = none ∧
    test [cash,⟨fstTransfer,none⟩] = none ∧ test [⟨received,some 1⟩] = none ∧
    test [part,cash] = none ∧ test [cash,transfer 2 1 12 1] = none ∧
    test [cash,transfer 2 2 0 1] = none ∧ test [cash,transfer 2 2 12 9] = none ∧
    test [first,transfer 5 2 7 4,deposit 4 3 20] = none ∧
    test [cash,part,strayRow] eight .account ⟨5,2⟩ = test [cash,part] ∧
    test [cash,part,strayRow] = none ∧
    test [cash,transfer 2 2 15 1,transfer 3 3 15 1] = test history ∧
    test [cash,transfer 2 2 15 1,transfer 2 3 15 1] = none := by
  repeat' first | apply And.intro | rfl



theorem attack :
    distribute eight first.cash [once.cash] cut = some ⟨30,0,40,20⟩ ∧
    distribute eight second.cash [once.cash] cut = some ⟨30,0,40,20⟩ ∧
    (test list).map (fun z => z.1.ledger.titleMoved) = some 20 ∧
    test [first,second,once,once] = none ∧
    test (list ++ [transfer 5 4 10 4]) = none ∧
    test (list ++ [transfer 5 4 20 4]) eight .payment = none ∧
    test (list ++ [transfer 6 4 1 1]) = none ∧
    test [first,second,{once with fromReceipt:=some 4}] = none ∧
    test [first,second,{once with fromReceipt:=some 4}] eight .payment =
      test list eight .payment ∧
    test [first,second,transfer 5 3 10 1,transfer 6 4 10 4] =
      test list ∧
    test [first,second,transfer 5 3 10 1,transfer 6 4 11 4] = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Rank.Local.Tests
