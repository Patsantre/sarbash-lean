import Dogma.RankDirectProofs
import Dogma.RankLocalTests


set_option autoImplicit false
namespace Dogma.Rank.Direct.Tests

def time (n : Nat) : Moment := ⟨5,n⟩
def cut := time 20
def loan (k : Nat) : Pact :=
  {pact with junior:=credit 8 30 10,senior:={credit 8 20 10 with deal:=3},terms:=.priority k}
def c := loan 10
def nominal := legacy .account
def capped : Rule := ⟨.account,.principal⟩
def shared : Rule := ⟨.account,.priority⟩
def signs (r : Rule) (p : Pact) := mark (.allocation r) (Order.marks p (Order.version p))

def test (xs : List Row) (r := shared) (p := c) (t := cut)
    (a : Option (Item Pursuit) := none) := run r p (signs r p) xs t a

def low (i n : Nat) : Row := ⟨(Series.Banks.deposit i i n).cash,.junior,true⟩
def high (i n : Nat) : Row := ⟨{Local.Tests.seniorPay n i with uid:=i},.senior,true⟩
def paid (i n : Nat) : Row := ⟨⟨i,3,time i,⟨8,10,30,.money 1,n⟩⟩,.assignee,true⟩
def remit (i n : Nat) (ps : List Part) : Row := ⟨send i i n,.forward ps,true⟩
def one (i n source : Nat) := remit i n [(source,n)]

def title (n : Nat) : Bond := ⟨8,3,22,.assignment,10,30,.doAct,.money 1,n⟩
def askAt (i : Nat) : Item Pursuit := ⟨88,2,time i,{ask with keep:=3}⟩
def seniorCall : Item Pursuit := ⟨89,3,time 4,⟨20,none,10,8,2⟩⟩

def history := [high 1 8,low 3 4]
def pending : Outcome := ⟨⟨⟨6,2,2,0⟩,2,some 0,none⟩,8,0,4⟩
def short : Outcome := ⟨⟨⟨6,4,2,0⟩,2,none,none⟩,8,0,4⟩
def executed := history ++ [one 5 2 3]
def done : Outcome := ⟨⟨⟨6,0,0,2⟩,0,some 0,some (title 2)⟩,8,0,4⟩




def oldRun (xs : List Local.Row) :=
  Local.run .account c (Local.Tests.signs c) xs cut none
def oldLow : Local.Row := ⟨⟨(low 3 4).cash,none⟩,true⟩

theorem repeat3475 :
    balance c.senior cut (history.map Row.cash) = ⟨8,2,0⟩ ∧
    balance c.junior cut (history.map Row.cash) = ⟨4,6,0⟩ ∧
    oldRun [⟨⟨(high 1 8).cash,none⟩,true⟩,oldLow] = none ∧
    oldRun [⟨⟨(high 1 8).cash,some 1⟩,true⟩,oldLow] = none ∧
    oldRun [oldLow] = some (⟨⟨6,4,10,0⟩,4,some 6,none⟩,false) ∧
    oldRun [oldLow,⟨⟨send 5 5 4,some 3⟩,true⟩] =
      some (⟨⟨6,0,6,4⟩,0,some 6,some (title 4)⟩,false) ∧
    test history = some (pending,false) ∧ test history nominal = some (short,false) ∧
    test history capped = some (pending,false) ∧
    test executed shared c (time 3) (some seniorCall) = some (pending,false) ∧
    test executed shared c (time 4) (some seniorCall) = some (pending,false) ∧
    test executed shared c cut (some seniorCall) = some (done,false) ∧
    test (history ++ [one 5 3 3]) = none ∧ test (history ++ [one 5 4 3]) nominal = none := by
  repeat' first | apply And.intro | rfl

theorem rightsAfter :
    test executed nominal = some (⟨⟨⟨6,2,0,2⟩,0,none,some (title 2)⟩,8,0,4⟩,false) ∧
    test executed capped = some (done,false) ∧
    pending.duty c = ⟨22,22,22,.agreement,30,20,.doAct,.money 1,2⟩ ∧
    pending.held = none ∧ done.held = some (title 2) ∧
    done.originals c = (credit 8 30 6,{c.senior with units:=0}) ∧
    test (executed ++ [high 6 1]) = none ∧ test (executed ++ [one 6 1 3]) = none ∧
    test (executed ++ [paid 6 3]) = none ∧ test (history ++ [paid 4 1,one 5 2 3]) = none ∧
    test (executed ++ [paid 6 2]) = some ({done with collected:=2},false) ∧
    ({done with collected:=2} : Outcome).held = none ∧
    test (executed ++ [paid 6 2,paid 7 1]) = none ∧
    test (executed ++ [paid 6 2,one 7 1 6]) = none := by
  repeat' first | apply And.intro | rfl

def remaining8 : Outcome := ⟨⟨⟨6,0,2,0⟩,0,some 2,none⟩,8,0,4⟩
def late := [low 1 4,one 2 3 1,high 3 6]
theorem variants :
    test history capped (loan 8) = some (pending,false) ∧
    test history shared (loan 8) = some (remaining8,false) ∧
    test history shared (loan 9) = some (⟨⟨⟨6,1,2,0⟩,1,some 1,none⟩,8,0,4⟩,false) ∧
    test history shared (loan 12) = some (pending,false) ∧
    test executed shared (loan 9) = none ∧ test executed capped (loan 9) = some (done,false) ∧
    test late shared (loan 5) = some (⟨⟨⟨6,0,1,3⟩,0,some 1,some (title 3)⟩,6,0,4⟩,false) ∧
    test [low 1 4,high 2 6,one 3 3 1] shared (loan 5) = none ∧
    test (late ++ [one 4 1 1]) shared (loan 5) = none ∧
    test (late ++ [one 4 1 1]) capped (loan 5) =
      some (⟨⟨⟨6,0,0,4⟩,0,some 0,some (title 4)⟩,6,0,4⟩,false) ∧
    test history ⟨.payment,.priority⟩ = none ∧
    test history shared {c with terms:=.fraction 1 2} = none ∧
    test history nominal {c with terms:=.fraction 1 2} =
      some ({pending with gross:=2},false) ∧
    test history nominal {c with terms:=.fraction 1 0} = none ∧
    test history nominal {c with terms:=.fraction 3 2} = none := by
  repeat' first | apply And.intro | rfl

def alternating :=
  [low 1 2,high 2 3,one 3 1 1,low 4 3,high 5 2,remit 6 4 [(1,1),(4,3)],paid 7 3]
def mixedEnd : Outcome := ⟨⟨⟨5,0,0,5⟩,0,some 0,some (title 5)⟩,5,3,5⟩
theorem interleaved :
    test alternating shared c (time 5) =
      some (⟨⟨⟨5,4,4,1⟩,4,some 0,some (title 1)⟩,5,0,5⟩,false) ∧
    test alternating = some (mixedEnd,false) ∧ mixedEnd.held = some (title 2) ∧
    test (alternating ++ [paid 8 2]) = some ({mixedEnd with collected:=5},false) ∧
    test (alternating ++ [paid 8 3]) = none ∧
    test (alternating ++ [high 8 1]) = none ∧
    test (alternating ++ [low 8 6]) = none ∧
    test [low 1 2,one 2 2 1,paid 3 2,one 4 1 3] = none ∧
    test [low 1 2,one 2 2 1,paid 3 2,low 4 1,one 5 1 4] =
      some (⟨⟨⟨7,0,7,3⟩,0,some 7,some (title 3)⟩,0,2,3⟩,false) := by
  repeat' first | apply And.intro | rfl

def receipts := [low 1 2,low 2 2]
def batch := remit 3 3 [(1,2),(2,1)]
def jointly := receipts ++ [batch]
def oneLeft : Outcome := ⟨⟨⟨6,1,7,3⟩,1,some 6,some (title 3)⟩,0,0,4⟩
def quota3 : Outcome := ⟨⟨⟨6,0,7,3⟩,0,some 7,some (title 3)⟩,0,0,3⟩



theorem twoPlusOne :
    test jointly = some (oneLeft,false) ∧
    sumBy (debit 1) jointly = 2 ∧ sumBy (debit 2) jointly = 1 ∧ sumBy sent jointly = 3 ∧
    test (jointly ++ [one 4 1 2]) =
      some (⟨⟨⟨6,0,6,4⟩,0,some 6,some (title 4)⟩,0,0,4⟩,false) ∧
    test (jointly ++ [one 4 1 1]) = none ∧
    test (receipts ++ [remit 3 3 [(1,1),(2,2)]]) = some (oneLeft,false) ∧
    test (receipts ++ [remit 3 3 [(1,1),(2,2)],one 4 1 2]) = none ∧
    test jointly nominal (loan 3) = some (quota3,false) ∧
    test jointly (legacy .payment) (loan 3) = some (oneLeft,false) ∧
    test (receipts ++ [remit 3 3 [(1,1),(2,2)]]) nominal (loan 3) = none ∧
    test (receipts ++ [remit 3 3 [(1,1),(2,2)]]) (legacy .payment) (loan 3) =
      some (oneLeft,false) := by
  repeat' first | apply And.intro | rfl

theorem attackBatch :
    test (receipts ++ [remit 3 3 []]) = none ∧
    test (receipts ++ [remit 3 3 [(1,1),(2,1)]]) = none ∧
    test (receipts ++ [remit 3 3 [(1,2),(2,2)]]) = none ∧
    test (receipts ++ [remit 3 3 [(1,3)]]) = none ∧
    test (receipts ++ [remit 3 3 [(1,1),(1,1),(2,1)]]) = none ∧
    test (receipts ++ [remit 3 3 [(1,2),(2,1),(4,0)]]) = none ∧
    test (receipts ++ [remit 3 3 [(1,2),(4,1)],low 4 2]) = none ∧
    test [low 1 2,high 2 2,batch] = none ∧
    test (jointly ++ [batch]) = none ∧
    test (jointly ++ [{one 4 1 2 with cash:={send 4 4 1 with uid:=3}}]) = none ∧
    test (jointly ++ [one 4 2 2,low 5 3]) = none ∧
    test (receipts ++ [one 3 1 1,remit 4 3 [(1,2),(2,1)]]) = none ∧
    test [low 1 2,low 2 2,high 3 8,remit 4 3 [(1,2),(2,1)]] = none := by
  repeat' first | apply And.intro | rfl

def deal (x : Row) (k : Nat) := {x with cash:={x.cash with deal:=k}}
def receiver (x : Row) (p : Nat) := {x with cash:={x.cash with what:={x.cash.what with recipient:=p}}}
def key (x : Row) (k : Nat) := {x with cash:={x.cash with what:={x.cash.what with forKey:=k}}}
def offer (x : Row) := {x with received:=false}
def atTime (x : Row) (i : Nat) := {x with cash:={x.cash with time:=time i}}

theorem switch :
    test [deal (high 1 8) 2,low 3 4] = none ∧ test [high 1 8,deal (low 3 4) 3] = none ∧
    test [receiver (high 1 8) 30,low 3 4] = none ∧ test [high 1 8,receiver (low 3 4) 20] = none ∧
    test [high 1 8,key (low 3 4) 7] = none ∧ test [key (high 1 8) 7,low 3 4] = none ∧
    test [⟨⟨1,3,time 1,⟨8,11,20,.money 1,8⟩⟩,.senior,true⟩] = none ∧
    test [⟨⟨1,3,time 1,⟨8,10,20,.money 2,8⟩⟩,.senior,true⟩] = none ∧
    test [high 1 0] = none ∧ test [high 1 8,high 2 3] = none ∧
    test (history ++ [deal (one 5 2 3) 3]) = none ∧
    test (history ++ [key (one 5 2 3) 8]) = none ∧
    test (history ++ [receiver (one 5 2 3) 31]) = none ∧
    test (executed ++ [receiver (paid 6 1) 20]) = none ∧
    test (executed ++ [deal (paid 6 1) 2]) = none ∧
    test (executed ++ [{paid 6 1 with route:=.junior}]) = none ∧
    test (executed ++ [{low 6 1 with route:=.assignee}]) = none := by
  repeat' first | apply And.intro | rfl

theorem dates :
    test [offer (high 1 8),low 3 4] = some (⟨⟨⟨6,4,10,0⟩,4,some 6,none⟩,0,0,4⟩,false) ∧
    test (history ++ [offer (one 5 2 3)]) = some (pending,false) ∧
    test [high 1 8,offer (low 3 4),one 5 2 3] = none ∧
    test [high 1 8,atTime (offer (low 1 4)) 3] = none ∧
    test [high 1 8,atTime (low 3 4) 1] = none ∧ test [low 3 4,high 1 8] = none ∧
    test [high 1 8,atTime (low 1 4) 3] = none ∧
    test (history ++ [atTime (one 5 3 3) 21]) = some (pending,false) ∧
    test (history ++ [atTime (one 5 3 3) 21]) shared c (time 21) = none ∧
    test [high 1 8,offer (low 2 4)] shared c cut (some (askAt 2)) = none ∧
    test history shared c cut (some {(askAt 2) with uid:=1}) = none ∧
    test history shared c cut (some (askAt 1)) = none := by
  repeat' first | apply And.intro | rfl

def action (x : Item Pursuit) (p := c) (r := shared) := test history r p cut (some x)
theorem actions :
    test [] shared c cut (some (askAt 0)) =
      some (⟨⟨⟨10,0,10,0⟩,0,some 10,none⟩,0,0,0⟩,true) ∧
    action (askAt 0) = some (pending,true) ∧ action (askAt 2) = some (pending,true) ∧
    action {(askAt 2) with what:={ask with actingThrough:=none,keep:=3}} = some (pending,true) ∧
    action (askAt 4) = some (pending,false) ∧ action seniorCall = some (pending,false) ∧
    action (askAt 21) = some (pending,false) ∧
    action (askAt 2) (loan 8) = some (remaining8,false) ∧
    action (askAt 2) (loan 8) capped = some (pending,true) ∧
    action {(askAt 2) with deal:=3} = some (pending,false) ∧
    action {(askAt 2) with what:={ask with underKey:=7}} = some (pending,false) ∧
    action {(askAt 2) with what:={ask with initiator:=20}} = some (pending,false) ∧
    action {(askAt 2) with what:={ask with requestedFrom:=11}} = some (pending,false) ∧
    action {(askAt 2) with what:={ask with keep:=0}} = some (pending,false) ∧
    test [high 1 10] shared c cut (some (askAt 2)) =
      some (⟨⟨⟨10,0,0,0⟩,0,some 0,none⟩,10,0,0⟩,false) ∧
    test receipts nominal (loan 3) cut (some (askAt 4)) =
      some (⟨⟨⟨6,3,10,0⟩,3,some 7,none⟩,0,0,3⟩,false) ∧
    test receipts (legacy .payment) (loan 3) cut (some (askAt 4)) =
      some (⟨⟨⟨6,4,10,0⟩,4,some 6,none⟩,0,0,4⟩,true) := by
  repeat' first | apply And.intro | rfl

def involved := {loan 8 with debtorAssent:=true}
def consent := mark (.first 8) ((10,Order.version involved)::Local.Tests.signs involved)
def performance : Quality.Event := ⟨(low 2 10).cash,7,true⟩
def compliance (p : Pact) (ms : Marks) (pre : List (Item Delivery)) :=
  first p ms 8 (time 2) [⟨.term,7⟩] .alternative pre performance []

theorem debtor :
    test history shared {c with knows:=false} = some (pending,false) ∧
    test history shared involved = none ∧ test history nominal involved = none ∧
    Local.obeys (loan 8) 8 (time 2) [⟨.term,7⟩] .alternative [] performance [] = some true ∧
    compliance (loan 8) consent [(high 1 8).cash] = none ∧
    compliance involved consent [] = some false ∧
    compliance involved consent [(high 1 7).cash] = some false ∧
    compliance involved consent [(high 1 8).cash] = some true ∧
    compliance {involved with knows:=false} consent [(high 1 8).cash] = some true ∧
    compliance involved (mark (.first 8) (Local.Tests.signs involved)) [(high 1 8).cash] = none ∧
    compliance involved (signs shared involved) [(high 1 8).cash] = none ∧
    compliance involved consent [(deal (high 1 8) 2).cash] = some false ∧
    compliance involved consent [(receiver (high 1 8) 30).cash] = some false := by
  repeat' first | apply And.intro | rfl

def verify (p : Pact) (ms : Marks) := run shared p ms history cut none
def docs := signs shared c
theorem documents :
    verify c docs = some (pending,false) ∧
    verify (loan 9) docs = none ∧ verify {c with serial:=23} docs = none ∧
    verify {c with senior:={c.senior with deal:=4}} docs = none ∧
    verify {c with junior:={c.junior with creditor:=31}} docs = none ∧
    verify c (mark (.allocation shared) (Order.marks c (Order.line c))) = none ∧
    verify c (mark (.allocation shared) [(30,Order.version c)]) = none ∧
    verify c (signs nominal c) = none ∧ verify c (signs capped c) = none ∧
    verify c (signs (legacy .payment) c) = none ∧
    test [] shared {c with juniorAssent:=false} = none ∧
    test [] shared {c with seniorAssent:=false} = none ∧
    test [] shared {c with senior:={c.senior with deal:=2}} = none ∧
    test [] shared {c with senior:={c.senior with object:=.money 2}} = none ∧
    test [] shared {c with senior:={c.senior with debtor:=11}} = none ∧
    test [] shared {c with senior:={c.senior with creditor:=30}} = none ∧
    test [] shared {c with senior:={c.senior with units:=0}} = none := by
  repeat' first | apply And.intro | rfl



theorem witness :
    Decision shared c docs history cut none pending false ∧
    Decision shared c docs history cut (some (askAt 2)) pending true ∧
    Decision shared c docs executed cut (some seniorCall) done false ∧
    Decision nominal c (signs nominal c) history cut none short false ∧
    Decision capped c (signs capped c) history cut none pending false ∧
    Decision shared c docs alternating cut none mixedEnd false ∧
    Decision shared c docs jointly cut none oneLeft false ∧
    Decision (legacy .payment) (loan 3) (signs (legacy .payment) (loan 3)) jointly cut none
      oneLeft false ∧
    Decision nominal {c with terms:=.fraction 1 2}
      (signs nominal {c with terms:=.fraction 1 2}) history cut none {pending with gross:=2} false := by
  repeat' first | exact (run_iff ..).mp rfl | apply And.intro

theorem rejected :
    ¬ ∃ z f, Decision shared c docs (history ++ [one 5 3 3]) cut none z f :=
  (refusal_iff ..).mp rfl

theorem restored : run shared c docs jointly cut none = some (oneLeft,false) :=
  (run_iff ..).mpr witness.2.2.2.2.2.2.1

def old (v : Series.Measure) (p : Pact) (es : List Series.Entry) :=
  (test (liftRows es) (legacy v) p).map (fun w => (w.1.allocation,w.2))



theorem replay :
    old .account Local.Tests.eight Local.Tests.history =
      some (⟨⟨10,0,30,30⟩,0,some 30,some (title 30)⟩,false) ∧
    old .account Local.Tests.eight Series.Banks.list =
      some (⟨⟨10,10,40,20⟩,10,some 30,some (title 20)⟩,false) ∧
    old .payment Local.Tests.eight Series.Banks.list =
      some (⟨⟨10,20,40,20⟩,20,some 20,some (title 20)⟩,false) ∧
    old .account (Local.Tests.high 29) [Local.Tests.cash,Local.Tests.last29] =
      some (⟨⟨10,1,0,29⟩,0,none,some (title 29)⟩,false) ∧
    old .account Local.Tests.half Series.Banks.twoOnes =
      some (⟨⟨48,0,59,1⟩,0,some 59,some (title 1)⟩,false) ∧
    old .payment Local.Tests.half Series.Banks.twoOnes = none ∧
    old .account pact Local.Tests.history =
      Series.Movement.review .account pact Local.Tests.history cut none ∧
    old .account Local.Tests.eight (Series.Banks.list ++ [Series.Banks.once]) = none := by
  repeat' first | apply And.intro | rfl



theorem rebase :
    Local.run .account (atAmount c 2) (Local.Tests.signs c) [oldLow] cut none = none ∧
    Local.run .account (atAmount c 2) (Local.Tests.signs (atAmount c 2)) [oldLow] cut none =
      some (short.allocation,false) ∧
    Local.run .account (atAmount c 0) (Local.Tests.signs (atAmount c 0)) [oldLow] cut none = none ∧
    test [high 1 10,low 3 4] = some (⟨⟨⟨6,0,0,0⟩,0,some 0,none⟩,10,0,4⟩,false) ∧
    test [high 1 10,low 3 4] nominal = some (⟨⟨⟨6,4,0,0⟩,0,none,none⟩,10,0,4⟩,false) ∧
    test history ⟨.payment,.principal⟩ = some (pending,false) ∧
    test history ⟨.payment,.principal⟩ {c with terms:=.fraction 3 4} =
      some ({pending with gross:=3},false) := by
  repeat' first | apply And.intro | rfl

end Dogma.Rank.Direct.Tests
