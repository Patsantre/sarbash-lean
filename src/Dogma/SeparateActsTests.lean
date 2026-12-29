import Dogma.SeparateActs
import Dogma.MeansSeveralTests
set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace Dogma.Secondary.Means.Instant.SeparateActs.Tests
open Offset
open Several (File Pool Entry)
open Several.Tests (first second debts letter receipt file entry)
open Instant.Test (finite item paid paper)

def capped := finite first
def one : Register.Event := ⟨51,18,⟨6,1⟩,.delivery 31 2⟩
def two : Register.Event := ⟨52,18,⟨6,2⟩,.delivery 41 2⟩
def three : Register.Event := ⟨53,19,⟨6,3⟩,.delivery 32 2⟩
def duplicate := {one with uid := 54, time := ⟨6,2⟩}
def payment := paid false 20 71 ⟨6,4⟩



structure Case where
  a : Facts := capped
  b : Facts := second
  rule : Clause := .each
  initialFund : Nat := 100
  residual : Nat := 100
  events : List Register.Event := []
  fromGroup : Bool := false
  firstAmount : Nat := 40
  secondAmount : Nat := 3
  saleAmount : Nat := 57
  asked : Nat := 1
  refused : Nat := 100

def notices (c : Case) : Papers :=
  let p := {paper with time := ⟨6,0⟩, what := {paper.what with amount := c.firstAmount}}
  let q := {p with uid := 41, time := ⟨6,1⟩, what := {p.what with amount := c.secondAmount}}
  let r := {letter with time := ⟨6,0⟩, what := {letter.what with amount := c.saleAmount}}
  fun j => if j=31 then some p else if j=41 then some q else if j=32 then some r else none

def dossier (c : Case) : File :=
  let a := {item 0 c.a c.refused with papers := notices c, entries := c.events}
  let g : Pool := ⟨"A",c.residual,[⟨"loan",.net c.a⟩,⟨"sale",.net c.b⟩]⟩
  let f := file a [.net c.b] [g,Several.Tests.separate "C" (.bank a.bank)] (Presentation.send c.asked)
  let filings := (Register.through c.events f.time).map fun e =>
    let title := match e.what with
      | .payment _ => "pay" ++ toString e.uid
      | .delivery k _ => "paper" ++ toString k
    {entry a e with title := title}
  {f with inventory := {f.inventory with filings := filings}}

def make (c : Case) : Input :=
  {file := dossier c
   clause := fun k => if k=8 then c.rule else .each
   opening := fun g => if g="A" then c.initialFund else 100
   funding := fun k => if c.fromGroup && k==71 then some "A" else none}

def numbers (i : Input) (v := Means.Reading.uncovered) :=
  (run v i).map fun r => [r.gate,r.cash,r.net,r.left,r.available,r.limits.block.lo,r.limits.block.hi]

def left (c : Case) :=
  (prepare (make c)).map fun p =>
    [Register.room p.2 c.a.principal,Register.room p.2 c.a.opposite,Register.room p.2 c.b.opposite]

def answers3 (i : Input) :=
  (examine .uncovered i,examine .exhaust i,examine .complete i)
def noneAllowed := (some Evidence.no,some Evidence.no,some Evidence.no)

def independent (cl : Clause) (z := 3) : Input :=
  {file := debts second (item 0 capped) z
   clause := fun k => if k=8 then cl else .each
   opening := fun _ => 100}

theorem repeatedNet :
    Several.Tests.figures (independent .each).file = some [100,0,0,100,97,3,3] ∧
    numbers (independent .each) = some [100,0,0,100,100,0,0] ∧
    numbers (independent .single) = some [100,0,0,100,97,3,3] ∧
    numbers (independent (.aggregate 40)) = numbers (independent .single) ∧
    answers3 (independent .each 1) = noneAllowed ∧
    answers3 (independent .single 3) = (some .yes,some .no,some .yes) ∧
    answers3 (independent .single 4) = (some .no,some .no,some .yes) ∧
    answers3 (independent .single 100) = (some .no,some .no,some .yes) ∧
    answers3 (independent .single 101) = noneAllowed := by
  repeat' first | apply And.intro | rfl

def full : Case := {events := [one,two,three], residual := 0}
def restricted : Case := {full with rule := .single, residual := 3}

theorem executed :
    left {} = some [100,43,57] ∧
    numbers (make {}) = some [100,0,0,100,100,0,0] ∧
    left {events := [one],residual := 60} = some [60,3,57] ∧
    left {events := [one,two],residual := 57} = some [57,0,57] ∧
    left full = some [0,0,0] ∧ numbers (make full) = some [100,0,100,0,0,0,0] ∧
    left restricted = some [3,3,0] ∧
    numbers (make restricted) = some [100,0,97,3,0,3,3] ∧
    left {full with rule := .single} = none ∧
    left {restricted with rule := .aggregate 40} = some [3,3,0] := by
  repeat' first | apply And.intro | rfl

def small : Case := {firstAmount := 10, events := [one], residual := 90}

theorem smallFirst :
    numbers (make small) = some [100,0,10,90,90,0,0] ∧
    numbers (make {small with rule := .single}) = some [100,0,10,90,57,33,33] ∧
    numbers (make {small with rule := .aggregate 40}) = some [100,0,10,90,87,3,3] ∧
    left {small with events := [one,two], rule := .single} = some [90,33,57] ∧
    left {small with events := [one,two], rule := .aggregate 40, residual := 87} =
      some [87,30,57] ∧
    left {small with events := [one,two], rule := .aggregate 40, secondAmount := 31} =
      some [90,33,57] ∧
    left {small with events := [one,two], secondAmount := 31, residual := 59} =
      some [59,2,57] := by
  repeat' first | apply And.intro | rfl

def scope (party claim top : Nat) : Facts :=
  {capped with ban := {capped.ban with
    scope := {byParty := some party, onClaim := some claim, above := top}}}

theorem scopeAndReceipt :
    left {events := [one,duplicate],residual := 60} = some [60,3,57] ∧
    left {events := [{one with what := .delivery 31 1}]} = some [100,43,57] ∧
    left {events := [{one with time := ⟨6,6⟩}]} = some [100,43,57] ∧
    left {events := [{one with time := ⟨6,5⟩}]} = none ∧
    left {events := [one],firstAmount := 41} = some [100,43,57] ∧
    left {events := [one,two],firstAmount := 41,rule := .single,residual := 97} =
      some [97,40,57] ∧
    numbers (make {a := scope 1 8 0, events := [one]}) = some [100,0,0,100,57,43,43] ∧
    left {a := first,rule := .single} = none ∧
    left {a := scope 2 8 40,rule := .single} = none ∧
    left {a := scope 1 9 40,rule := .single} = none ∧
    left {rule := .aggregate 41} = none := by
  repeat' first | apply And.intro | rfl

def shared : Case := {a := first,initialFund := 80,residual := 80,saleAmount := 30}
def taken : Case := {shared with events := [receipt],residual := 50}
def outside : Case := {shared with events := [payment]}

theorem ledgerEdge :
    numbers (make shared) = some [100,0,0,100,80,20,20] ∧
    numbers (make outside) = some [100,20,0,80,80,0,0] ∧
    left outside = some [80,43,57] ∧
    numbers (make {outside with fromGroup := true,residual := 60}) =
      some [100,20,0,80,60,20,20] ∧
    left {outside with fromGroup := true} = none ∧ left {outside with residual := 60} = none ∧
    numbers (make taken) = some [100,0,30,70,50,20,20] ∧
    left taken = some [70,43,27] ∧ left {taken with residual := 80} = none ∧
    numbers (make {taken with initialFund := 110,residual := 80}) =
      some [100,0,30,70,70,0,0] ∧
    left {taken with events := [receipt,{receipt with uid := 16,time := ⟨6,2⟩}]} =
      some [70,43,27] ∧
    numbers (make {taken with events := [receipt,payment]}) = some [100,20,30,50,50,0,0] ∧
    left {taken with events := [receipt,payment],residual := 30} = none ∧
    numbers (make {taken with events := [receipt,payment],residual := 30,fromGroup := true}) =
      some [100,20,30,50,30,20,20] := by
  repeat' first | apply And.intro | rfl

theorem groupAndGate :
    numbers (make {shared with a := capped}) = some [100,0,0,100,80,20,20] ∧
    answers3 (make {shared with asked := 20}) = (some .yes,some .no,some .yes) ∧
    answers3 (make {shared with asked := 21}) = (some .no,some .no,some .yes) ∧
    answers3 (make {shared with asked := 101}) = noneAllowed ∧
    numbers (make {shared with refused := 80}) = some [80,0,0,100,80,0,0] ∧
    numbers (make {shared with refused := 0}) = some [0,0,0,100,80,0,0] ∧
    numbers (make {shared with initialFund := 42,residual := 42}) = none ∧
    numbers (make {shared with events := [one],residual := 40}) =
      some [100,0,40,60,40,20,20] ∧
    numbers (make {shared with
      events := [one,three,payment],fromGroup := true,
      residual := 0}) = none := by
  repeat' first | apply And.intro | rfl

def loan : Entry := ⟨"loan",.net capped⟩
def sale : Entry := ⟨"sale",.net second⟩



theorem witness :
    Basis (make {}) 100 {} ∧ Plan (make {}) {} 100 ∧ ¬ Plan (make {}) {} 101 := by
  have a : Use (make {}) {} 100 loan 43 ∧ 43 ≤ 100 := by
    apply (reserved_iff (make {}) {} 100 100 "loan" capped 43).mpr
    exact .next (x:=40) (y:=3) (by decide) ⟨40,rfl⟩ rfl (by decide)
      (.next (x:=3) (y:=0) (by decide) ⟨3,rfl⟩ rfl (by decide) (.done _ _ _))
  have b : Use (make {}) {} 57 sale 57 ∧ 57 ≤ 57 := by
    apply (reserved_iff (make {}) {} 57 57 "sale" second 57).mpr
    exact .next (x:=57) (y:=0) (by decide) ⟨57,rfl⟩ rfl (by decide) (.done _ _ _)
  refine ⟨(prepare_iff ..).mp rfl,?_,?_⟩
  · exact .cons (x:=100) (y:=0)
      (.cons (x:=43) (y:=57) a.1 a.2 (.cons (x:=57) (y:=0) b.1 b.2 (.nil _ _)))
      (Nat.le_refl _) (.cons (x:=0) (y:=0) ((group_iff ..).mpr ⟨Nat.zero_le _,Nat.zero_le _⟩)
        (Nat.zero_le _) (.nil _ _))
  · rw [plan_iff]; change ¬101 ≤ 100; decide



theorem singleLimit :
    Basis (independent .single) 100 {} ∧ Plan (independent .single) {} 97 ∧
    ¬ Plan (independent .single) {} 98 ∧
    ¬ Use (independent .single) {} 100 loan 43 := by
  refine ⟨(prepare_iff ..).mp rfl,(plan_iff ..).mpr (Nat.le_refl _),?_,?_⟩
  · rw [plan_iff]; change ¬98 ≤ 97; decide
  · rw [use_iff]; change ¬(43 ≤ 100 ∧ 43 ≤ 40); decide

def limited := make {shared with a := capped}



theorem refute :
    ¬ (∀ i : Input, Basis i 100 {} →
      (∃ g ∈ i.file.inventory.pools, g.rows = [loan,sale]) →
      Use i {} 100 loan 43 → Use i {} 57 sale 57 → Plan i {} 100) := by
  intro claim
  have h : Basis limited 100 {} := (prepare_iff ..).mp rfl
  have yes := claim limited h
    ⟨⟨"A",80,[loan,sale]⟩,List.Mem.head _,rfl⟩
    ((use_iff ..).mpr ⟨by decide,Nat.le_refl _⟩)
    ((use_iff ..).mpr ⟨Nat.le_refl _,Nat.le_refl _⟩)
  have no : 100 ≤ 80 := (plan_iff ..).mp yes
  omega

def abundant : Input :=
  {independent .each 101 with file := debts (Several.Tests.next 80) (item 0 capped) 101}

theorem forbid101 (v : Means.Reading) :
    Basis abundant 100 {} ∧ Plan abundant {} 100 ∧ ¬ Plan abundant {} 101 ∧
    examine v abundant = some .no := by
  have h : Basis abundant 100 {} := (prepare_iff ..).mp rfl
  refine ⟨h,(plan_iff ..).mpr (Nat.le_refl _),?_,aboveDebt v h (by decide)⟩
  intro yes
  have no : 101 + (0+0) ≤ 100 := noOverdraft h _ yes
  omega

def plain (f : File) : Input := ⟨f,fun _ => .each,fun _ => 100,fun _ => none⟩
def reversePay := paid true 20 71 ⟨6,4⟩

theorem cashAndPaper :
    numbers (plain (Several.Tests.pair (item 57 capped))) = some [100,0,0,100,100,0,0] ∧
    numbers (plain (Several.Tests.pair (item 56 capped))) = some [100,0,0,100,99,1,1] ∧
    numbers (plain Several.Tests.accounts) = some [100,0,0,100,100,0,0] ∧
    numbers (make {events := [reversePay]}) = some [100,0,0,100,80,20,20] ∧
    left {events := [reversePay]} = some [100,23,57] ∧
    numbers (plain (Several.Tests.waitFor ⟨6,4⟩)) = some [100,0,0,100,36,64,64] ∧
    numbers (plain (Several.Tests.waitFor ⟨6,5⟩)) = some [0,0,0,100,36,0,0] ∧
    numbers (plain Several.Tests.twice) = none ∧
    numbers (plain (debts Several.Tests.aliasDebt)) = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Secondary.Means.Instant.SeparateActs.Tests
