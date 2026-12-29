import Dogma.PartialExchangeClaims
import Dogma.LawfulMeasureTests


set_option autoImplicit false
namespace Dogma.PartialExchange.Tests
open Exchange Exchange.Batch Redress Redress.ExchangeFile
open Recovery.Examples (atPos three four)

def sale (taken paid : Nat) (more : Entries := []) : Ledger :=
  ⟨Batch.Trials.sale 4 10,Batch.Trials.record taken paid ++ more,Trials.due,true,none⟩

def act (r : Remedy) (n : Nat) : Act := ⟨Trials.chosen r,n⟩
def endAt := atPos 6
def cut (d : Ledger) (r : Remedy) (n : Nat) := used d (act r n) endAt

def lab (paid : Nat) (x := Trials.accident) (whenKnown := atPos 0) : Ledger :=
  let o := Batch.Trials.sale 1 60
  let job := {o.supply with debt := {goods 1 with object := .work 19}}
  ⟨{o with supply:=job,due:=⟨11,0⟩},Batch.Trials.record 0 paid,⟨10,0⟩,
    true,some (whenKnown,x)⟩

def buyer : Petition := ⟨Recovery.Examples.file .yes,Recovery.Examples.x,.independent,none⟩

def seller : Petition :=
  ⟨{buyer.f with breach := ⟨price 40,atPos 1,.missing⟩,grade:=some (atPos 1,.deliberate)},
    ⟨56,7,8,0,1,atPos 2,true,1,8⟩,.independent,none⟩

def against (a : Act) := {seller with origin:=.act a}

def ten : Bond := ⟨55,7,7,.derived 7,0,1,.doAct,.money 1,10⟩
def eight : Bond := ⟨56,7,8,.derived 8,1,0,.doAct,.money 1,8⟩
def owed (d : Ledger) := (read d endAt).map fun z => (acceptedValue d.o z,earned d z,room d z)

def rightNow (d : Ledger) (s : Side) (p : Petition) :=
  answer .both d s none p endAt

def near : Ledger :=
  ⟨Batch.Trials.sale 60 1,Batch.Trials.record 59 0,Trials.due,true,none⟩

theorem b930Last :
    read (lab 59) (atPos 1) = some ⟨0,59⟩ ∧
    Rest.room (lab 59).sale .abandon (atPos 1) = 1 ∧
    effect (lab 59) (act .abandon 1) endAt = some ⟨0,0,1⟩ ∧
    cut (lab 59) .suspend 1 = true ∧ cut (lab 59) .abandon 2 = false ∧
    cut (lab 59) .abandon 60 = false ∧ cut (lab 60) .abandon 1 = false ∧
    cut (lab 59 {Trials.accident with notReplaceableInTime:=false}) .abandon 1 = false ∧
    cut (lab 59 {Trials.accident with knownToCustomer:=false}) .abandon 1 = false ∧
    cut (lab 59 Trials.accident (atPos 2)) .abandon 1 = false ∧
    cut (lab 59 Trials.accident (atPos 1)) .abandon 1 = true ∧
    may (lab 59) (atPos 1) 0 .abandon 1 = false ∧
    rightNow (lab 59) .buyer
      {buyer with f:={buyer.f with breach:=⟨(lab 59).o.lot,atPos 0,.missing⟩}} = (none,none) ∧
    owed near = some (59,59,1) ∧ cut near .abandon 1 = true ∧ cut near .abandon 2 = false := by
  repeat' first | apply And.intro | rfl

def full := sale 4 0
def dueEight : Answer := (some .culpable,some (eight,⟨0,8,0⟩,false))

theorem b931Second :
    owed full = some (40,40,0) ∧ cut full .suspend 1 = false ∧
    cut full .abandon 1 = false ∧
    hearing .both full none buyer seller endAt = some ((none,none),dueEight) ∧
    Recovery.compensation (face full .seller) seller.f seller.x endAt =
      some (eight,⟨0,8,0⟩) ∧
    owed (sale 4 39) = some (40,1,0) ∧ rightNow (sale 4 39) .seller seller = dueEight ∧
    Recovery.compensation (face (sale 4 39) .seller) seller.f seller.x endAt = none ∧
    rightNow (sale 4 40) .seller seller = (none,none) ∧
    rightNow full .seller {seller with origin:=.principal} = (none,none) ∧
    rightNow {full with o:={full.o with due:=atPos 1}} .seller seller = (none,none) ∧
    rightNow (sale 0 0) .seller seller = (none,none) ∧
    answer .both full .seller none seller (atPos 1) = (none,none) ∧
    answer .both full .seller none seller (atPos 2) = dueEight := by
  repeat' first | apply And.intro | rfl

def part := sale 1 0 [three,four]
def stop := act .suspend 30
def exit30 := act .abandon 30
def exit31 := act .abandon 31
def overClaim := {against exit31 with unit:=some 31}
def claim3 (attached : Bool) : Answer := (some .culpable,some (ten,⟨7,3,0⟩,attached))
def free : Answer := (some .lawful,none)

theorem b931bPartial :
    owed part = some (10,10,30) ∧
    effect part exit30 endAt = some ⟨10,0,30⟩ ∧
    effect part stop endAt = some ⟨10,30,0⟩ ∧
    effect part exit31 endAt = none ∧ excess part exit31 endAt = some 1 ∧
    effect part (act .suspend 31) endAt = none ∧
    excess part (act .suspend 31) endAt = some 1 ∧
    hearing .refusal part (some exit30) buyer (against exit30) endAt =
      some (claim3 true,free) ∧
    hearing .both part (some stop) buyer (against stop) endAt = some (claim3 true,free) ∧
    hearing .refusal part (some stop) buyer (against stop) endAt = some (claim3 false,free) ∧
    hearing .both part (some exit31) buyer (overClaim) endAt =
      some (claim3 false,dueEight) ∧
    hearing .both part (some stop) buyer seller endAt = some (claim3 true,dueEight) ∧
    hearing .both part none buyer seller endAt = some (claim3 false,dueEight) := by
  repeat' first | apply And.intro | rfl


def via (d : Ledger) (a : Act) (p : Petition) :=
  answer .both d .seller (some a) p endAt

def byExcess (e : Evidence) :=
  {overClaim with f:={seller.f with wrongful:=⟨atPos 1,e⟩}}

theorem proveExcess :
    via part exit31 (against exit31) = (none,none) ∧
    via part exit31 {overClaim with unit:=some 30} = (none,none) ∧
    via part exit31 {overClaim with unit:=some 32} = (none,none) ∧
    via part exit31 (byExcess .unknown) = (some .pending,none) ∧
    via part exit31 (byExcess .no) = free ∧
    via part exit31 (byExcess .conflict) = (some .inconsistent,none) ∧
    via part exit31 (byExcess .yes) = dueEight ∧
    via part exit31 {overClaim with x:={seller.x with linked:=false}} = (none,none) ∧
    via {part with o:={part.o with due:=atPos 2}} exit31 (overClaim) = (none,none) ∧
    via part exit31 (against exit30) = (none,none) ∧
    via part exit30 (against stop) = (none,none) ∧
    via part stop {against stop with x:={seller.x with victim:=1}} = (none,none) ∧
    via part stop {against stop with x:={seller.x with atTime:=atPos 0}} = (none,none) ∧
    via part stop {against stop with f:={seller.f with
      breach:=⟨{price 40 with source:=72},atPos 1,.missing⟩}} = (none,none) ∧
    via part (act .abandon 41) (against (act .abandon 41)) = (none,none) := by
  repeat' first | apply And.intro | rfl

def draw (u : Attachment) (s : Side) (a : Act) (p : Petition) (x y z : Nat) :=
  collect u part s (some a) p endAt ⟨x,y,z⟩

theorem names :
    draw .both .buyer stop buyer 3 0 0 = true ∧ draw .both .buyer stop buyer 0 3 0 = true ∧
    draw .both .buyer stop buyer 1 2 0 = true ∧ draw .both .buyer stop buyer 3 3 0 = false ∧
    draw .refusal .buyer stop buyer 0 3 0 = false ∧ draw .refusal .buyer exit30 buyer 0 3 0 = true ∧
    draw .both .seller exit31 (overClaim) 5 0 3 = true ∧
    draw .both .seller exit31 (overClaim) 8 0 1 = false ∧
    draw .both .seller exit31 (overClaim) 0 1 0 = false ∧
    draw .both .seller exit30 (against exit30) 1 0 0 = false ∧
    hearing .both part none buyer {seller with x:={seller.x with id:=55}} endAt = none ∧
    hearing .both part none buyer {seller with x:={seller.x with units:=10}} endAt =
      some (claim3 false,(some .culpable,some ({eight with units:=10},⟨0,10,0⟩,false))) := by
  repeat' first | apply And.intro | rfl


def shift (j : Nat) : Petition :=
  {buyer with f:={buyer.f with breach:=⟨goods 4,atPos j,.missing⟩,
                                wrongful:=⟨atPos 2,.yes⟩,grade:=some (atPos 2,.simple)},
              x:={buyer.x with atTime:=atPos 2}}

def pay10 := sent (price 40) 10 24 (atPos 5)
def fixed := sale 1 0 [three,four,pay10]
def repay := sent eight 5 25 (atPos 6)

theorem chronology :
    grant .both part .buyer (some stop) (shift 1) (atPos 1) = none ∧
    grant .both part .buyer (some stop) (shift 1) (atPos 2) =
      some (ten,⟨0,10,0⟩,true) ∧
    grant .both part .buyer (some stop) (shift 1) (atPos 3) =
      some (ten,⟨3,7,0⟩,true) ∧
    answer .both part .buyer (some stop) (shift 1) (atPos 4) = claim3 true ∧
    answer .both part .buyer (some stop) (shift 2) (atPos 4) = claim3 false ∧
    answer .both part .buyer (some stop) buyer (atPos 0) = (some .pending,none) ∧
    owed fixed = some (10,0,30) ∧ rightNow fixed .seller seller = dueEight ∧
    rightNow fixed .seller {seller with f:={seller.f with breach:=⟨price 40,atPos 5,.missing⟩}} =
      (none,none) ∧
    rightNow (sale 1 0 [three,four,pay10,repay]) .seller seller =
      (some .culpable,some (eight,⟨5,3,0⟩,false)) ∧
    rightNow (sale 1 0 [repay]) .seller {seller with x:={seller.x with id:=59}} =
      (some .culpable,some ({eight with key:=59},⟨0,8,0⟩,false)) := by
  repeat' first | apply And.intro | rfl

def demandPrice (d : Ledger) (n : Nat) :=
  (read d endAt).map fun z =>
    decideClaim .accepted d.o {} (primary d) z endAt {} (priceClaim d.o n) (room d z)

theorem earnedOnly :
    demandPrice full 40 = some .pass ∧ demandPrice full 41 = some .amount ∧
    demandPrice part 10 = some .pass ∧ demandPrice part 11 = some .suspension ∧
    owed (sale 1 7) = some (10,3,30) ∧ demandPrice (sale 1 7) 3 = some .pass ∧
    cut (sale 1 7) .abandon 30 = true ∧ cut (sale 1 7) .abandon 31 = false ∧
    owed (sale 1 12) = some (10,0,28) ∧ cut (sale 1 12) .suspend 28 = true ∧
    cut (sale 1 12) .suspend 29 = false ∧ rightNow (sale 1 12) .seller seller = (none,none) ∧
    owed (sale 1 40) = some (10,0,0) ∧ cut (sale 1 40) .suspend 1 = false ∧
    rightNow (sale 1 40) .buyer buyer = (some .culpable,some (ten,⟨0,10,0⟩,false)) := by
  repeat' first | apply And.intro | rfl

def bad := {three with what:={three.what with recipient:=0}}
def specialRule := {part with o:={part.o with rules:={abandon:={mandatory:=some 29}}}}
def late := {pay10 with time:=⟨3,1⟩,uid:=9}

theorem malformed :
    read (sale 1 0 [three,three]) endAt = none ∧
    read (sale 1 0 [{three with uid:=1}]) endAt = none ∧
    read (sale 1 41) endAt = none ∧ read (sale 5 0) endAt = none ∧
    read (sale 1 0 [{pay10 with what:={pay10.what with recipient:=3}}]) endAt = none ∧
    grant .both (sale 1 0 [bad]) .buyer none buyer endAt = none ∧
    grant .both (sale 1 0 [{three with time:=atPos 0}]) .buyer none buyer endAt = none ∧
    grant .both part .buyer none {buyer with x:={buyer.x with id:=8}} endAt = none ∧
    grant .both part .buyer none {buyer with x:={buyer.x with currency:=2}} endAt = none ∧
    cut (sale 1 0 [{three with uid:=9}]) .abandon 30 = false ∧
    cut (sale 1 0 [{three with time:=atPos 1}]) .abandon 30 = false ∧
    cut (sale 1 0 [late]) .abandon 30 = true ∧
    cut {part with interlocked:=false} .abandon 30 = false ∧
    cut {part with o:={part.o with divisiblePrice:=false}} .abandon 30 = false ∧
    cut specialRule .abandon 30 = false ∧ cut specialRule .suspend 30 = true ∧
    cut specialRule .abandon 29 = true ∧ excess specialRule exit30 endAt = none ∧
    cut part .suspend 0 = false ∧ used part stop (atPos 0) = false ∧
    used part {stop with v:={stop.v with declaration:={stop.v.declaration with
      what:=⟨1,3,8⟩}}} endAt = false := by
  repeat' first | apply And.intro | rfl

def empty := sale 0 0 [three,four]
def all40 := act .suspend 40

theorem overlap :
    hearing .both empty (some all40) buyer (against all40) endAt =
      some (claim3 true,free) ∧
    Recovery.bothWays .both empty.sale buyer.f buyer.x all40.v
      (objection (against all40) all40 endAt).reason endAt =
      some ((ten,⟨7,3,0⟩,true),none) ∧
    (Fault.Refusal.examine empty.sale all40.v endAt
      (objection (against all40) all40 endAt)).isSome = true ∧
    Recovery.compensation part.sale buyer.f buyer.x endAt = none ∧
    Fault.Refusal.examine part.sale stop.v endAt (objection (against stop) stop endAt) = none ∧
    (defend part .seller (some stop) (against stop) endAt).isSome = true := by
  repeat' first | apply And.intro | rfl

theorem witness :
    Correct .both part .buyer (some stop) buyer endAt (claim3 true) ∧
    Correct .both part .seller (some stop) (against stop) endAt free :=
  ((both_iff ..).mp (show hearing .both part (some stop) buyer (against stop) endAt =
    some (claim3 true,free) from rfl)).2.2



theorem noTotals :
    ¬ ∃ f : Option Totals → Option Award, ∀ d : Ledger,
      f (read d endAt) = grant .both d .buyer (some stop) buyer endAt := by
  rintro ⟨f,ok⟩
  have a : f (some ⟨1,0⟩) = some (ten,⟨7,3,0⟩,true) := ok part
  have b : f (some ⟨1,0⟩) = some (ten,⟨0,10,0⟩,true) := ok (sale 1 0)
  rw [a] at b
  contradiction

theorem noBlanket :
    ¬ ∃ f : Option Act → Answer, ∀ p : Petition,
      f (some stop) = via part stop p := by
  rintro ⟨f,ok⟩
  have a : f (some stop) = (some .lawful,none) := ok (against stop)
  have b : f (some stop) = (some .culpable,some (eight,⟨0,8,0⟩,false)) := ok seller
  rw [a] at b
  contradiction

theorem wholeAnswer :
    evaluate .both part stop buyer (against stop) endAt =
      some ⟨⟨1,0⟩,10,true,true,some ⟨10,30,0⟩,none,claim3 true,free⟩ ∧
    evaluate .both part exit31 buyer overClaim endAt =
      some ⟨⟨1,0⟩,10,false,false,none,some 1,claim3 false,dueEight⟩ ∧
    evaluate .both part exit31 buyer (against exit31) endAt =
      some ⟨⟨1,0⟩,10,false,false,none,some 1,claim3 false,(none,none)⟩ ∧
    evaluate .both specialRule stop buyer seller endAt =
      some ⟨⟨1,0⟩,10,true,false,some ⟨10,30,0⟩,none,claim3 true,dueEight⟩ ∧
    evaluate .both part stop buyer seller (atPos 0) = none := by
  repeat' first | apply And.intro | rfl

theorem ready :
    Describes .both part stop buyer (against stop) endAt
      ⟨⟨1,0⟩,10,true,true,some ⟨10,30,0⟩,none,claim3 true,free⟩ :=
  (evaluate_iff ..).mp wholeAnswer.1

end Dogma.PartialExchange.Tests
