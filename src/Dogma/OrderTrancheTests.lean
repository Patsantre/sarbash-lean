import Dogma.OrderTrancheDecision



set_option autoImplicit false
namespace Dogma.Rank.Tranche.Tests
open Direct (Row Part)

def c : Pact :=
  {pact with senior := {Rank.credit 8 20 100 with deal := 3, source := 7},
             junior := Rank.credit 8 30 100, terms := .fraction 3 4}
def half := {c with terms := .fraction 1 2}
def time (n : Nat) : Moment := ⟨5,n⟩
def top := time 30
def hi (i n : Nat) : Row :=
  ⟨⟨40+i,3,time i,⟨8,10,20,.money 1,n⟩⟩,.senior,true⟩
def lo (i n : Nat) : Row :=
  ⟨⟨40+i,2,time i,⟨8,10,30,.money 1,n⟩⟩,.junior,true⟩
def toHigh (i n : Nat) (ps : List Part) : Row :=
  ⟨⟨40+i,22,time i,⟨22,30,20,.money 1,n⟩⟩,.forward ps,true⟩
def toLow (i n : Nat) (ps : List Part) : Row :=
  ⟨⟨40+i,22,time i,⟨22,20,30,.money 1,n⟩⟩,.forward ps,true⟩
def read (xs : List Row) (p := c) (k := 0) (t := top) (a : Option (Item Pursuit) := none) :=
  run p k (marks p k) xs t a
def shares (xs : List Row) (p := c) (k := 0) (t := top) :=
  (read xs p k t).map fun u =>
    (u.1.high.plan,u.1.low.plan,u.1.high.duty.units,u.1.low.duty.units)

def steps := [lo 1 2,hi 2 2,lo 3 2]
def divided := [hi 1 30,lo 3 10]

theorem schedule :
    shares steps half 2 (time 1) = some (2,0,2,0) ∧
    shares steps half 2 (time 2) = some (3,1,1,0) ∧
    shares steps half 2 (time 3) = some (4,2,2,0) ∧
    shares [hi 1 3] half 2 = some (2,1,0,1) ∧
    shares divided = some (30,10,0,0) ∧
    shares [hi 1 39] = some (29,10,0,10) ∧
    shares [lo 1 1,lo 2 1] = some (1,1,1,0) ∧
    shares [lo 1 2] = some (1,1,1,0) ∧
    shares [lo 1 1] = some (0,1,0,0) ∧
    shares [] = some (0,0,0,0) := by
  repeat' first | apply And.intro | rfl

theorem signatures :
    Local.quoted c = true ∧ Rank.quoted c = false ∧
    consent c 0 (marks c 2) = false ∧ consent half 0 (marks c 0) = false ∧
    consent c 0 [(0,20,Order.version c),(0,30,Order.line c)] = false ∧
    consent c 0 (marks {c with senior := {c.senior with source := 8}} 0) = false ∧
    consent c 0 (marks {c with serial := 23} 0) = false ∧
    read [] {c with senior := {c.senior with deal := 2}} = none ∧
    read [] {c with senior := {c.senior with debtor := 11}} = none ∧
    read [] {c with senior := {c.senior with creditor := 30}} = none ∧
    read [] {c with senior := {c.senior with object := .money 2}} = none ∧
    read [] {c with juniorAssent := false} = none ∧
    read [] {c with terms := .fraction 1 0} = none ∧
    read [] {c with terms := .fraction 5 4} = none := by
  repeat' first | apply And.intro | rfl

def dueHigh (n : Nat) : Bond := ⟨22,22,22,.agreement,30,20,.doAct,.money 1,n⟩
def dueLow (n : Nat) : Bond := ⟨22,22,22,.agreement,20,30,.doAct,.money 1,n⟩
def claimHigh (n : Nat) : Bond := ⟨8,3,22,.statute,10,30,.doAct,.money 1,n⟩
def claimLow (n : Nat) : Bond := ⟨8,2,22,.statute,10,20,.doAct,.money 1,n⟩
def sent12 := toHigh 3 12 [(41,12)]
def sent10 := toLow 3 10 [(41,10)]
def sent30 := toHigh 7 30 [(45,30)]
def stageA : Report :=
  ⟨⟨0,30,0,dueHigh 30,30,c.senior,0,none⟩,
    ⟨40,10,40,dueLow 0,0,{c.junior with units := 60},0,none⟩⟩
def stageB : Report :=
  ⟨⟨0,30,12,dueHigh 18,18,{c.senior with units := 88},12,
       some ⟨claimHigh 12,.p042l004c000_2 (Order.version c) 0 [sent12]⟩⟩,
    ⟨40,10,28,dueLow 0,0,{c.junior with units := 60},0,none⟩⟩
def partialPay (got : Bool) := [lo 1 40,{sent12 with received := got}]
def partialResult (got : Bool) := read (partialPay got)
def reverseHistory := [hi 1 40,sent10,lo 5 40,sent30]
def both : Report :=
  ⟨⟨40,60,60,dueHigh 0,0,{c.senior with units := 30},30,
       some ⟨claimHigh 30,.p042l004c000_2 (Order.version c) 0 [sent30]⟩⟩,
    ⟨40,20,20,dueLow 0,0,{c.junior with units := 50},10,
       some ⟨claimLow 10,.p042l004c000_2 (Order.version c) 0 [sent10]⟩⟩⟩

theorem actualPayment :
    read [lo 1 40] = some (stageA,false) ∧
    partialResult false = some (stageA,false) ∧ partialResult true = some (stageB,false) ∧
    read (partialPay true) c 0 (time 2) = some (stageA,false) ∧
    Evidence.conclude [false,true] (fun b =>
      (partialResult b).any (fun y => y.1.high.transfer.isSome)) = .unknown ∧
    shares [hi 1 20,lo 2 40] = some (45,15,25,0) ∧
    shares [hi 1 20,lo 2 40,toHigh 3 12 [(42,12)],hi 4 5] = some (48,17,11,0) := by
  repeat' first | apply And.intro | rfl

theorem switch :
    shares reverseHistory c 0 (time 1) = some (30,10,0,10) ∧
    shares reverseHistory c 0 (time 3) = some (30,10,0,0) ∧
    shares reverseHistory c 0 (time 5) = some (60,20,30,0) ∧
    read reverseHistory = some (both,false) ∧
    read [hi 1 40,lo 2 40,sent10] = none := by
  repeat' first | apply And.intro | rfl

theorem witness (z f) :
    Decision c 0 (marks c 0) reverseHistory top none z f ↔ z = both ∧ f = false := by
  have ok : run c 0 (marks c 0) reverseHistory top none = some (both,false) := switch.2.2.2.1
  rw [← run_iff,ok]
  simp [eq_comm]

def shortage := {c with senior := {c.senior with units := 29}}
def size (xs : List Row) (p := c) :=
  (read xs p).map fun u =>
    (u.1.high.duty.units,u.1.high.transferable,u.1.high.received,u.1.high.original.units)

theorem insufficient :
    size [lo 1 40] shortage = some (30,29,0,29) ∧
    size [lo 1 40,toHigh 2 29 [(41,29)]] shortage = some (1,0,29,0) ∧
    read [lo 1 40,toHigh 2 30 [(41,30)]] shortage = none ∧
    read [lo 1 40,toHigh 2 29 [(41,29)],hi 3 1] shortage = none ∧
    read [hi 1 101] = none ∧ read [lo 1 80,lo 2 21] = none := by
  repeat' first | apply And.intro | rfl

def halves := [lo 1 2,lo 2 2]
def batch := toHigh 3 3 [(41,2),(42,1)]
def batch2 := toHigh 3 2 [(41,2)]
theorem attacks :
    size (halves ++ [batch]) = some (0,0,3,97) ∧
    size (halves ++ [batch2,toHigh 4 1 [(42,1)]]) = some (0,0,3,97) ∧
    read (halves ++ [batch2,toHigh 4 1 [(41,1)]]) = none ∧
    read (halves ++ [toHigh 3 3 [(41,1),(41,1),(42,1)]]) = none ∧
    read (halves ++ [toHigh 3 3 [(41,1),(42,1)]]) = none ∧
    read (halves ++ [toHigh 3 3 [(41,3)]]) = none ∧
    read (halves ++ [toHigh 3 4 [(41,2),(42,2)]]) = none ∧
    read [lo 1 2,toHigh 2 1 [(43,1)],lo 3 2] = none ∧
    read [hi 1 40,toHigh 2 10 [(41,10)]] = none ∧
    read [lo 1 40,toLow 2 10 [(41,10)]] = none ∧
    read [hi 1 40,toLow 2 11 [(41,11)]] = none ∧
    read [hi 1 40,toLow 2 1 [(999,1)]] = none ∧
    read [hi 1 40,lo 2 2,toLow 3 1 [(42,1)]] = none ∧
    read [{lo 1 40 with received := false},sent12] = none ∧
    read [lo 1 40,{sent12 with cash := {sent12.cash with deal := 3}}] = none ∧
    read [lo 1 40,{sent12 with cash := {sent12.cash with uid := 41}}] = none ∧
    read [lo 1 40,{sent12 with cash := {sent12.cash with time := time 1}}] = none ∧
    read [lo 1 40,{sent12 with route := .assignee}] = none ∧
    read [lo 1 40,sent12,sent12] = none ∧ read [sent12,lo 1 40] = none ∧
    read [{lo 1 40 with cash := {(lo 1 40).cash with deal := 3}}] = none ∧
    read [hi 1 40,{lo 1 2 with received := false}] = none := by
  repeat' first | apply And.intro | rfl


def byHigh (i n : Nat) : Item Pursuit := ⟨99,3,time i,⟨20,none,10,8,n⟩⟩
def byLow (i n : Nat) : Item Pursuit := ⟨98,2,time i,⟨30,some 31,10,8,n⟩⟩
def action (xs : List Row) (q : Item Pursuit) (p := c) (k := 0) (t := top) :=
  (read xs p k t (some q)).map Prod.snd

theorem pursuit :
    action [] (byHigh 1 4) = some true ∧ action [] (byLow 1 4) = some true ∧
    action [] (byHigh 1 2) half 2 = some false ∧
    action [] (byHigh 1 3) half 2 = some true ∧
    action [] (byLow 1 1) half 2 = some true ∧
    action [] (byLow 1 1) = some false ∧
    action [lo 1 1] (byLow 2 1) = some true ∧
    action [] (byHigh 3 4) c 0 (time 2) = some false ∧
    action [] {byHigh 3 4 with deal := 2} = some false ∧
    action [] {byLow 3 4 with what := {(byLow 3 4).what with requestedFrom := 11}} = some false ∧
    action [] {byLow 3 4 with what := {(byLow 3 4).what with initiator := 20}} = some false ∧
    action [] {byHigh 3 4 with what := {(byHigh 3 4).what with underKey := 9}} = some false ∧
    action [] {byHigh 3 4 with what := {(byHigh 3 4).what with actingThrough := some 32}} =
      some true ∧
    action [] (byLow 1 0) = some false ∧
    action [hi 1 100] (byHigh 2 4) = some false ∧
    action [lo 1 40] (byLow 2 4) shortage = some false ∧
    action [hi 1 40] (byLow 2 4) = some false ∧
    action reverseHistory (byLow 2 4) = some false ∧
    action reverseHistory (byLow 4 4) = some true ∧
    action [hi 1 40] (byLow 1 4) = none ∧
    action [hi 1 40] {byLow 2 4 with uid := 41} = none ∧
    read [lo 1 40] c 0 top (some (byLow 0 4)) = some (stageA,true) ∧
    read [lo 1 40] c 0 top (some (byHigh 2 4)) = some (stageA,false) := by
  repeat' first | apply And.intro | rfl

def member := {c with debtorAssent := true}
def signs (p : Pact) (n : Nat) : Direct.Marks :=
  Direct.mark (.first n) ((10,Order.version p)::Order.marks p (Order.version p))
def full : Quality.Event := ⟨(lo 5 100).cash,7,true⟩
def part : Quality.Event := ⟨(lo 5 1).cash,7,true⟩
def rules : List Standard.Rule := [⟨.term,7⟩]
def earlier (n : Nat) := [(hi 1 4).cash,(hi 3 n).cash]
def check (pre : List (Item Delivery)) (post : List (Item Delivery) := [])
    (e := full) (p := member) (ss := signs member 8) :=
  (first p ss 8 (time 5) rules .alternative pre e post).map
    fun z => (z.1,z.2.finished,z.2.place)

theorem beforeFirst :
    Local.bound c 10 = false ∧ Local.bound member 10 = true ∧
    read [hi 1 40] member = none ∧
    check (earlier 3) = some (false,true,.yes) ∧
    check (earlier 4) = some (true,true,.yes) ∧
    check (earlier 4) [] part = some (true,false,.yes) ∧
    check (earlier 3) [(hi 6 1).cash] = some (false,true,.yes) ∧
    check (earlier 3) [(toHigh 6 1 [(45,1)]).cash] = some (false,true,.yes) ∧
    check (earlier 4) [] {full with place := 9} = some (true,false,.no) ∧
    check (earlier 4) [] full {member with knows := false} = some (true,true,.yes) ∧
    check (earlier 4) [] full c = none ∧
    check [(hi 1 101).cash] = none ∧ check [(hi 5 8).cash] = none ∧
    check [(lo 1 1).cash,(hi 2 8).cash] = none ∧
    check [{(hi 1 8).cash with deal := 2}] = none ∧
    check (earlier 4) [] {full with received := false} = none ∧
    check (earlier 4) [] full member (signs member 7) = none ∧
    check (earlier 4) [] full member (signs {member with serial := 21} 8) = none ∧
    check (earlier 4) [] full member (signs {member with terms := .fraction 1 2} 8) = none ∧
    check (earlier 4) [] full member
      (Direct.mark (.first 8) (Order.marks member (Order.version member))) = none ∧
    Direct.first member (signs member 8) 8 (time 5) rules .alternative (earlier 4) full [] =
      none := by
  repeat' first | apply And.intro | rfl

def old (xs : List Row) (a : Option (Item Pursuit) := none) :=
  let rule := Direct.legacy .account
  let ms := Direct.mark (.allocation rule) (Order.marks c (Order.version c))
  (Direct.run rule c ms xs top a).map fun z =>
    (z.1.gross,z.1.allocation.ledger.toForward,z.1.allocation.ledger.titleMoved,z.2)

theorem replay :
    old divided = some (7,7,0,false) ∧ shares divided = some (30,10,0,0) ∧
    old [hi 1 40] (some (byHigh 0 4)) = some (0,0,0,false) ∧
    shares [hi 1 40] = some (30,10,0,10) ∧
    old [hi 1 40,sent10] = none ∧ shares [hi 1 40,sent10] = some (30,10,0,0) ∧
    old (partialPay true) = some (30,18,12,false) ∧
    size (partialPay true) = some (18,18,12,88) ∧
    old [hi 1 20,lo 2 40] = some (30,30,0,false) := by
  repeat' first | apply And.intro | rfl



theorem rival :
    let a := halves ++ [toHigh 3 2 [(41,2)]]
    let b := halves ++ [toHigh 3 2 [(42,2)]]
    size a = size b ∧ size (a ++ [toHigh 4 1 [(41,1)]]) = none ∧
      size (b ++ [toHigh 4 1 [(41,1)]]) = some (0,0,3,97) := by
  exact ⟨rfl,rfl,rfl⟩


def plan40 := proposal c 0 40 1
def planSign : Order.Pool.Marks := [(20,plan40),(30,plan40)]

theorem bridges :
    plan40.rows = [(c.senior,30),(c.junior,10)] ∧
    Order.Pool.accepted plan40 planSign = true ∧
    Order.Pool.accepted (proposal c 0 39 1) planSign = false ∧
    Order.Pool.budget (proposal shortage 0 40 1) = false ∧
    Order.Pool.binds plan40 planSign 10 = false ∧
    Local.bound c 10 = false ∧
    (read [hi 1 40] {c with knows := false}) = read [hi 1 40] ∧
    read [hi 1 40] {c with debtorAssent := true} = none := by
  repeat' first | apply And.intro | rfl

theorem refusal :
    ¬ ∃ z f, Decision c 0 (marks c 0)
      (halves ++ [batch2,toHigh 4 1 [(41,1)]]) top none z f :=
  (refusal_iff ..).mp rfl

end Dogma.Rank.Tranche.Tests
