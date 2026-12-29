import Dogma.ExchangeRatioRights



set_option autoImplicit false
namespace Dogma.ExchangeTime.Ratio.Tests
open Linked Linked.Quantity
open Dogma.Exchange.Batch (Entries)

def parts (key : Key) : Instalments.Policy :=
  ⟨true,false,false,[⟨.terms,key,none,none⟩],.citation,.ordinary⟩

def sale (p q start : Nat) (xs : Entries) : Input :=
  let f := Linked.Tests.withTape (Linked.Tests.buy start) xs
  let x := {f.x with
    advance := {f.x.advance with claim := {f.x.advance.claim with units := p}}
    principal := {f.x.principal with units := q}
    agreedLast := some 5}
  {f := {f with x := x}
   e := Linked.Quantity.Tests.atSix q false
   reply := .waiting
   sites := DefaultTime.base.places
   clock := .reasonable
   defence := .cooperation
   terms := .uniform
   money := parts 7
   goods := parts 8}

def paid (m : Nat) := sale 80 100 40 (if m = 0 then [] else [remit m 3 1 1])
def half := paid 40
def receivedAt (i : Input) (k : Nat) (a : Timing.Fixed.Reply := .received) :=
  {i with
    e := {i.e with act := {i.e.act with what := {i.e.act.what with units := k}},
                   received := a == Timing.Fixed.Reply.received}
    reply := a}

def date (i : Input) (day pos : Nat) :=
  {i with e := {i.e with act := {i.e.act with time := ⟨day,pos⟩}}}
def amend (i : Input) (x : Exchange) := {i with f := {i.f with x := x}}
def test (i : Input) (why : Reason) (w : Way) (n : Nat) :=
  i.ask (fun _ => harm) why w n
def past (i : Input) := test i .overdue
def legacy (i : Input) (w : Way) (n : Nat) :=
  (compareAt i.clock i.f i.e i.sites i.reply .with328 i.defence w n harm).map Findings.available
def brief (i : Input) :=
  (i.evaluate fun _ => harm).map fun r => (r.state,r.period,r.losses)
def capAt (i : Input) :=
  (i.evaluate fun _ => harm).map Report.past
def value (i : Input) :=
  (i.evaluate fun _ => harm).bind Report.value

theorem oldRejection :
    half.x.matched = true ∧ half.p = 80 ∧ half.q = 100 ∧ received half.x = 40 ∧
    may .with328 .explanation half.x .decline 50 = false ∧
    may .with328 .explanation half.x .stop 50 = false ∧
    legacy half .decline 50 = some false ∧ legacy half .stop 50 = some false ∧
    brief half = some (⟨⟨0,40⟩,80⟩,some ⟨4,8⟩,true) ∧
    capAt half = some (.part ⟨4000,80⟩) ∧
    past half .decline 50 = some true ∧ past half .stop 50 = some true ∧
    past half .decline 51 = some false ∧ past half .stop 51 = some false ∧
    past half .stop 0 = some false := by
  repeat' first | apply And.intro | rfl

theorem ends :
    past (paid 0) .decline 100 = some true ∧ past (paid 0) .stop 100 = some true ∧
    past (paid 0) .decline 101 = some false ∧
    brief (paid 80) = some (⟨⟨0,80⟩,80⟩,some ⟨4,8⟩,false) ∧
    past (paid 80) .decline 1 = some false ∧ past (paid 80) .stop 1 = some false ∧
    (paid 81).read = none ∧ (sale 0 100 1 []).read = none ∧ (sale 80 0 1 []).read = none := by
  repeat' first | apply And.intro | rfl

def changed := {half with terms := .split 40 20}
def forged := {half with terms := .agreed ⟨1,1⟩}

theorem attack :
    (Scale.mk 1 1).exact 40 = some 40 ∧ (Scale.mk 1 1).exact 80 = some 80 ∧
    past forged .decline 60 = none ∧ capAt forged = some .outside ∧
    past {half with terms := .agreed ⟨4,5⟩} .stop 50 = none ∧
    past {half with terms := .agreed ⟨5,4⟩} .stop 50 = some true ∧
    past {half with terms := .agreed ⟨10,8⟩} .stop 51 = some false ∧
    past {half with terms := .agreed ⟨5,0⟩} .stop 1 = none ∧
    past {half with terms := .unknown} .decline 1 = none ∧
    past {half with terms := .split 80 10} .decline 1 = none ∧
    past {half with terms := .split 40 101} .decline 1 = none ∧
    past (amend half {half.f.x with matched := false}) .stop 1 = none := by
  repeat' first | apply And.intro | rfl

theorem twoPrices :
    changed.read = half.read ∧ changed.f = half.f ∧
    past half .decline 80 = some false ∧ past changed .decline 80 = some true ∧
    past changed .stop 81 = some false ∧
    past {paid 20 with terms := changed.terms} .stop 90 = some true ∧
    past {paid 20 with terms := changed.terms} .stop 91 = some false ∧
    past {paid 60 with terms := changed.terms} .stop 40 = some true ∧
    past {paid 60 with terms := changed.terms} .stop 41 = some false ∧
    ((value (receivedAt changed 60)).bind fun v => v.acceptedPrice.exact 1) = some 60 ∧
    ((value (receivedAt changed 60)).bind fun v => v.unpaidAccepted.exact 1) = some 20 := by
  repeat' first | apply And.intro | rfl



theorem noHistoryOnly :
    ¬∃ f : Contract → Option Bool, ∀ i : Input, f i.f = past i .decline 80 := by
  rintro ⟨f,r⟩
  have eq := (r half).symm.trans (r changed)
  have x : past half .decline 80 = some false := rfl
  have y : past changed .decline 80 = some true := rfl
  rw [x,y] at eq
  contradiction

theorem turnover :
    value (receivedAt half 60) = some ⟨⟨4000,80⟩,⟨4800,100⟩,⟨800,100⟩,⟨3200,100⟩⟩ ∧
    past (receivedAt half 60) .stop 40 = some true ∧
    past (receivedAt half 60) .decline 41 = some false ∧
    past (receivedAt half 60 .refused) .decline 50 = some true ∧
    past (receivedAt half 20) .decline 50 = some true ∧
    past (receivedAt half 100) .stop 1 = some false ∧
    past (receivedAt half 100) .decline 1 = some false ∧
    (receivedAt half 101).read = none ∧
    ((value (receivedAt half 1)).bind fun v => v.acceptedPrice.exact 1) = none := by
  repeat' first | apply And.intro | rfl

def fraction := paid 41
def pieces := sale 80 100 40 [remit 1 2 1 1,remit 3 2 2 2]
theorem fractional :
    capAt fraction = some (.part ⟨3900,80⟩) ∧
    (Scale.mk 3900 80).exact 1 = none ∧ 3900 % 80 = 60 ∧
    past fraction .decline 48 = some true ∧ past fraction .stop 49 = some false ∧
    capAt pieces = some (.part ⟨7600,80⟩) ∧ past pieces .stop 95 = some true ∧
    past pieces .decline 96 = some false ∧
    (1*100/80 + 3*100/80 : Nat) = 4 ∧ ((1+3)*100/80 : Nat) = 5 := by
  repeat' first | apply And.intro | rfl

def waitAll := amend half {half.f.x with change := .waitUntilFull}
def warning (i : Input) := amend i {i.f.x with obvious := true}
def barred := amend half {half.f.x with change := .excluded}
def blocked := amend half {half.f.x with advance :=
    {half.f.x.advance with blocked := [DefaultTime.missing]}}

theorem reasons :
    test (date half 5 9) .waiting .stop 1 = some false ∧
    test (date half 5 9) .threat .stop 1 = some false ∧
    past (date half 5 9) .decline 1 = some false ∧
    test (date (warning half) 5 9) .threat .decline 50 = some true ∧
    test (date (warning half) 5 9) .threat .stop 51 = some false ∧
    brief (date (warning half) 5 9) = some (⟨⟨0,40⟩,0⟩,some ⟨4,8⟩,false) ∧
    test (warning half) .threat .stop 1 = some false ∧
    test (date waitAll 4 1) .waiting .stop 100 = some true ∧
    test (date waitAll 4 1) .waiting .decline 1 = some false ∧
    test (receivedAt waitAll 60) .waiting .stop 41 = some false ∧
    test waitAll .waiting .stop 100 = some true ∧
    legacy waitAll .stop 100 = some true ∧
    test {waitAll with terms := .unknown} .waiting .stop 100 = some true ∧
    past {waitAll with terms := .unknown} .decline 50 = none ∧
    past waitAll .decline 100 = some false ∧ past waitAll .decline 50 = some true ∧
    past waitAll .stop 51 = some false ∧
    test (amend (paid 80) {(paid 80).f.x with change := .waitUntilFull})
      .waiting .stop 1 = some false := by
  repeat' first | apply And.intro | rfl

theorem exclusions :
    past barred .stop 1 = some false ∧ past barred .decline 1 = some false ∧
    barred.losses (fun _ => harm) = true ∧
    past (amend half {half.f.x with reciprocal := false}) .decline 1 = some false ∧
    past blocked .decline 50 = some false ∧ blocked.losses (fun _ => harm) = false ∧
    past {blocked with defence := .absent} .decline 50 = some true ∧
    half.losses (fun _ => {harm with caused := false}) = false := by
  repeat' first | apply And.intro | rfl

def closed := {half with goods := {half.goods with separable := false}}
def together := {half with goods := {half.goods with together := true}}
def indivisible := {paid 0 with goods := closed.goods}
def silent := {half with money := {half.money with provisions := []}}
def consent := {silent with voluntary := [1]}

theorem piecesAllowed :
    capAt closed = some .outside ∧ capAt together = some .outside ∧
    (receivedAt closed 60).read = none ∧
    past indivisible .decline 100 = some true ∧ past indivisible .decline 99 = some false ∧
    ({half with money := {half.money with separable := false}} : Input).read = none ∧
    silent.read = none ∧ past consent .stop 50 = some true ∧
    ({silent with voluntary := [9]} : Input).read = none := by
  repeat' first | apply And.intro | rfl



def firstCash := [remit 12 3 1 1,remit 8 4 2 2,remit 20 6 2 3]
def staged (xs : Entries) :=
  let i := sale 80 100 40 xs
  {amend i {i.f.x with agreedLast := some 9} with earlier := [⟨4,40⟩,⟨7,60⟩]}
def credit := staged (firstCash ++ [remit 40 10 0 4,remit 1 11 3 2])
def fifth := date (warning credit) 5 3
def eighth := date (warning credit) 8 3

theorem instalments :
    brief (date credit 4 3) = some (⟨⟨0,20⟩,0⟩,none,false) ∧
    brief fifth = some (⟨⟨0,20⟩,40⟩,none,true) ∧
    past fifth .decline 25 = some true ∧ past fifth .stop 26 = some false ∧
    test fifth .threat .stop 50 = some true ∧ test fifth .threat .stop 51 = some false ∧
    past (receivedAt fifth 40) .decline 10 = some true ∧
    past (receivedAt fifth 40) .decline 11 = some false ∧
    past (date credit 6 1) .stop 25 = some true ∧
    brief (date credit 6 3) = some (⟨⟨0,40⟩,40⟩,some ⟨7,11⟩,true) ∧
    past (date credit 6 3) .decline 1 = some false ∧
    past (date credit 7 9) .decline 1 = some false ∧
    brief eighth = some (⟨⟨0,40⟩,60⟩,some ⟨7,11⟩,true) ∧
    past eighth .decline 25 = some true ∧ test eighth .threat .decline 25 = some true ∧
    past eighth .decline 26 = some false ∧ test eighth .threat .decline 26 = some false ∧
    past (date credit 9 9) .stop 26 = some false ∧ past (date (staged firstCash) 10 0) .stop 50 = some true := by
  repeat' first | apply And.intro | rfl

def lossOn (d : Nat) (s : Step) := {harm with caused := decide (s.day = d)}
def settled := date credit 10 1
theorem cured :
    brief settled = some (⟨⟨0,80⟩,80⟩,some ⟨7,11⟩,true) ∧
    settled.losses (lossOn 4) = true ∧ settled.losses (lossOn 9) = true ∧
    (date (staged (firstCash ++ [remit 40 9 9 4])) 10 1).losses (lossOn 9) = false ∧
    past settled .decline 1 = some false ∧ past settled .stop 1 = some false ∧
    (date credit 11 2).read = settled.read ∧ (date credit 11 3).read = none ∧
    ({credit with earlier := [⟨4,40⟩,⟨4,60⟩]} : Input).read = none ∧
    ({credit with earlier := [⟨4,40⟩,⟨6,39⟩]} : Input).read = none ∧
    ({credit with earlier := [⟨9,40⟩]} : Input).read = none ∧
    ({credit with earlier := [⟨3,80⟩]} : Input).read = none ∧
    ({staged [] with money := {half.money with separable := false}} : Input).read = none ∧
    ({staged [] with money := {half.money with together := true}} : Input).read = none ∧
    (staged []).read = some ⟨⟨0,0⟩,40⟩ := by
  repeat' first | apply And.intro | rfl

def called := date (amend half {half.f.x with
    agreedLast := none
    calls := [Linked.Quantity.Tests.call]}) 10 3

theorem clocks :
    past (date called 6 3) .decline 50 = some true ∧
    past (date {called with clock := .demand .presentation} 6 3) .decline 1 = some false ∧
    past {called with clock := .demand .presentation} .stop 50 = some true ∧
    past {called with clock := .demand .receipt} .stop 1 = some false ∧
    past {half with clock := .demand .receipt} .stop 50 = some true ∧
    ({called with earlier := [⟨4,20⟩],clock := .demand .receipt} : Input).read = none ∧
    test {warning called with clock := .demand .receipt} .threat .decline 50 = some false := by
  repeat' first | apply And.intro | rfl

def other := {remit 40 4 1 2 with deal := 3}
def pastGoods := {(Linked.Quantity.Tests.atSix 60 true).act with uid := 3,time := ⟨5,4⟩}
def delivered := sale 80 100 40 [remit 40 3 1 1,other,pastGoods]

theorem journal :
    brief delivered = some (⟨⟨60,40⟩,80⟩,some ⟨4,8⟩,true) ∧
    past delivered .decline 41 = some false ∧ past delivered .stop 40 = some true ∧
    (receivedAt delivered 40).read = some ⟨⟨100,40⟩,80⟩ ∧
    ({half with f := {half.f with complete := false}} : Input).read = none ∧
    ({half with e := ⟨remit 20 6 3 19,1,true⟩,reply := .received} : Input).read = none ∧
    ({half with reply := .received} : Input).read = none ∧
    (sale 80 100 40 [remit 40 3 1 1,remit 20 6 3 9]).read = none ∧
    (sale 80 100 40 [remit 40 3 1 1,remit 1 4 3 1]).read = none := by
  repeat' first | apply And.intro | rfl

open Dogma.Exchange.Batch

def equal := sale 100 100 40 [remit 40 3 1 1]
def triple := receivedAt (sale 300 100 60 [remit 120 3 1 1]) 70
def batch : Order :=
  {Dogma.Exchange.Batch.Trials.sale 100 3 .advance with
    cash := triple.price
    supply := triple.goods.forDebt triple.lot
    due := ⟨5,9⟩}

theorem multiples :
    legacy equal .stop 60 = some true ∧ past equal .stop 60 = some true ∧
    legacy equal .decline 61 = some false ∧ past equal .decline 61 = some false ∧
    triple.read = some ⟨⟨70,120⟩,300⟩ ∧
    totals batch triple.history triple.now = some ⟨70,120⟩ ∧
    supplyLimit batch ⟨70,120⟩ triple.now = some 30 ∧
    exitLimit batch ⟨70,120⟩ triple.now = some 30 ∧
    past triple .stop 30 = some true ∧ past triple .decline 31 = some false ∧
    supplyLimit batch ⟨0,121⟩ triple.now = none ∧
    capAt (sale 300 100 60 [remit 121 3 1 1]) = some (.part ⟨17900,300⟩) := by
  repeat' first | apply And.intro | rfl

def high := {half with f := {half.f with startAmount := 80}}
def initial := date (staged []) 5 3


theorem startIsNotPrice :
    brief high = some (⟨⟨0,40⟩,80⟩,none,true) ∧
    brief half = some (⟨⟨0,40⟩,80⟩,some ⟨4,8⟩,true) ∧
    past high .decline 50 = some true ∧ past high .stop 51 = some false ∧
    capAt high = some (.part ⟨4000,80⟩) := by
  repeat' first | apply And.intro | rfl

theorem dividedBeforePayment :
    past initial .stop 50 = some true ∧ past initial .stop 51 = some false ∧
    test (warning initial) .threat .decline 50 = some true ∧
    test (warning initial) .threat .decline 51 = some false ∧
    past {initial with terms := .unknown} .decline 50 = none := by
  repeat' first | apply And.intro | rfl

end Dogma.ExchangeTime.Ratio.Tests
