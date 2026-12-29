import Dogma.OutsideRole
import Dogma.SalePartsScope
import Dogma.SaleTitlesTests
import Dogma.SaleNumbers

set_option autoImplicit false
namespace Dogma.Sale.Parts.Tests
open Signed Titles
open Dogma.Sale.Titles.Tests (sale article cash startGoods startMoney)

def four : Ticket := {cash with act := Bilateral.four}
def one : Ticket :=
  ⟨{pay with uid := 4, time := ⟨2,3⟩, what := {pay.what with units := 1}},some 85,false⟩
def stock : Stock := ⟨4,[(85,1),(86,4)]⟩
def ordinary := [row sale .delivery]
def early := [row sale .conclusion]
def reserve (i : Nat) := [row sale (.retained ⟨2,i⟩)]
def beforeCash : File := {sale with log := [article,four,one], cut := ⟨2,3⟩}
def shift (x : Ticket) (i : Nat) := {x with act := {x.act with time := ⟨2,i⟩}}
def afterCash : File :=
  {beforeCash with log := [shift four 1,shift one 2,shift article 3]}
def atPos (f : File) (i : Nat) := asOf f ⟨2,i⟩
def start (f : File) := asOf f ⟨1,1⟩
def fourOnly := atPos beforeCash 2



theorem rejection :
    fourOnly = {sale with log := [article,four,one]} ∧
    seen fourOnly = [article,four] ∧
    deal fourOnly = exampleFile [give,Bilateral.four] ∧
    Signed.read book (deal fourOnly) = some ⟨⟨1,0,0⟩,⟨4,1,0⟩,20,4⟩ ∧
    matchesTicket fourOnly four = false ∧
    Titles.inspect fourOnly = none ∧ Titles.answer fourOnly .successive = none ∧
    Titles.inspect {sale with log := [article,four]} = none ∧
    Titles.inspect {sale with log := [four]} = none ∧
    Parts.inspect fourOnly (single fourOnly) = none ∧
    Parts.inspect fourOnly stock = some ⟨⟨1,0,0⟩,⟨4,1,0⟩,20,4⟩ := by
  repeat' first | apply And.intro | rfl


def panel (f : File) (ds := ordinary) (w := Reading.successive) :=
  (Parts.inspect f stock, Parts.answer f stock ds w 84, Parts.answer f stock ds w 85,
    Parts.answer f stock ds w 86)

def expected (a b : Account) (holder cash84 cash85 : Person)
    (g p : Option Outstanding.Request) (xs : List Ticket) :=
  (some (Report.mk a b holder b.credited),
   some (View.mk (some ⟨6,holder,84,cash84⟩) g p xs),
   some (View.mk (some ⟨6,holder,85,cash85⟩) g p xs),
   some (View.mk (some ⟨6,holder,86,20⟩) g p xs))

def dueOne : Outstanding.Request := ⟨7,8,⟨10,20,.doAct,.money 1,1⟩⟩
def dueFour : Outstanding.Request := ⟨7,8,⟨10,20,.doAct,.money 1,4⟩⟩
def opening :=
  expected ⟨0,1,0⟩ ⟨0,5,0⟩ 10 20 20 (some startGoods) (some startMoney) []

theorem goodsFirst :
    panel (start beforeCash) = opening ∧
    panel (atPos beforeCash 1) =
      expected ⟨1,0,0⟩ ⟨0,5,0⟩ 20 20 20 none (some startMoney) [article] ∧
    panel fourOnly =
      expected ⟨1,0,0⟩ ⟨4,1,0⟩ 20 10 20 none (some dueOne) [article,four] ∧
    panel beforeCash =
      expected ⟨1,0,0⟩ ⟨5,0,0⟩ 20 10 10 none none [article,four,one] := by
  repeat' first | apply And.intro | rfl

theorem goodsLast :
    panel (start afterCash) = opening ∧
    panel (atPos afterCash 1) =
      expected ⟨0,1,0⟩ ⟨4,1,0⟩ 10 10 20 (some startGoods) (some dueOne) [shift four 1] ∧
    panel (atPos afterCash 2) =
      expected ⟨0,1,0⟩ ⟨5,0,0⟩ 10 10 10 (some startGoods) none [shift four 1,shift one 2] ∧
    panel afterCash = expected ⟨1,0,0⟩ ⟨5,0,0⟩ 20 10 10 none none
      [shift four 1,shift one 2,shift article 3] := by
  repeat' first | apply And.intro | rfl

def unitFirst : File :=
  {beforeCash with log := [shift one 1,shift article 2,shift four 3]}

theorem unitDoesNotSweep :
    panel (atPos unitFirst 1) =
      expected ⟨0,1,0⟩ ⟨1,4,0⟩ 10 20 10 (some startGoods) (some dueFour) [shift one 1] ∧
    panel (atPos unitFirst 2) =
      expected ⟨1,0,0⟩ ⟨1,4,0⟩ 20 20 10 none (some dueFour) [shift one 1,shift article 2] ∧
    panel unitFirst = expected ⟨1,0,0⟩ ⟨5,0,0⟩ 20 10 10 none none
      [shift one 1,shift article 2,shift four 3] := by
  repeat' first | apply And.intro | rfl



def twoUnits : File := {beforeCash with log :=
  [article,{shift one 2 with package := some 84, act := {four.act with what := one.act.what}},one]}
def coins : Stock := ⟨1,[(85,1),(86,1)]⟩

theorem stillOpen :
    Parts.answer (atPos twoUnits 2) coins ordinary .successive 85 =
      some ⟨some ⟨6,20,85,20⟩,none,some dueFour,
        [article,⟨{four.act with what := one.act.what},some 84,false⟩]⟩ ∧
    Parts.inspect twoUnits coins = some ⟨⟨1,0,0⟩,⟨2,3,0⟩,20,2⟩ ∧
    Parts.answer twoUnits coins ordinary .successive 85 =
      some ⟨some ⟨6,20,85,10⟩,none,some (Outstanding.call 3),twoUnits.log⟩ ∧
    Parts.answer twoUnits coins ordinary .successive 86 =
      some ⟨some ⟨6,20,86,20⟩,none,some (Outstanding.call 3),twoUnits.log⟩ := by
  repeat' first | apply And.intro | rfl

theorem endpoints :
    panel (start afterCash) ordinary .endpoints = opening ∧
    Parts.answer (atPos afterCash 1) stock ordinary .endpoints 84 =
      some ⟨none,some startGoods,some dueOne,[shift four 1]⟩ ∧
    Parts.answer fourOnly stock ordinary .endpoints 85 =
      some ⟨none,none,some dueOne,[article,four]⟩ ∧
    Parts.answer (atPos afterCash 2) stock ordinary .endpoints 85 =
      some ⟨none,some startGoods,none,[shift four 1,shift one 2]⟩ ∧
    panel beforeCash ordinary .endpoints = panel beforeCash ∧
    panel afterCash ordinary .endpoints = panel afterCash := by
  repeat' first | apply And.intro | rfl

def ask (f : File) (ds : Register) (k := 84) :=
  Parts.answer f stock ds .successive k

theorem clauses :
    ask (start beforeCash) ordinary =
      some ⟨some ⟨6,10,84,20⟩,some startGoods,some startMoney,[]⟩ ∧
    ask (start beforeCash) early =
      some ⟨some ⟨6,20,84,20⟩,some startGoods,some startMoney,[]⟩ ∧
    ask (atPos afterCash 1) early =
      some ⟨some ⟨6,20,84,10⟩,some startGoods,some dueOne,[shift four 1]⟩ ∧
    ask (atPos beforeCash 1) early = ask (atPos beforeCash 1) ordinary ∧
    ask fourOnly (reserve 3) =
      some ⟨some ⟨6,10,84,10⟩,none,some dueOne,[article,four]⟩ ∧
    ask beforeCash (reserve 3) = ask beforeCash ordinary ∧
    ask beforeCash (reserve 2) =
      some ⟨some ⟨6,10,84,10⟩,none,none,[article,four,one]⟩ ∧
    ask (atPos afterCash 2) (reserve 2) =
      some ⟨some ⟨6,10,84,10⟩,some startGoods,none,[shift four 1,shift one 2]⟩ ∧
    ask afterCash (reserve 2) = ask afterCash ordinary ∧
    ask (asOf beforeCash ⟨1,0⟩) early = none ∧
    ask beforeCash [] = none ∧ ask beforeCash (ordinary ++ early) = none ∧
    ask beforeCash [(⟨2,terms⟩,.conclusion)] = none ∧
    ask beforeCash [(⟨1,seven⟩,.conclusion)] = none := by
  repeat' first | apply And.intro | rfl



def substitute : File :=
  {beforeCash with log := [article,{four with package := some 86},one]}
def cashAt (f : File) (k : Key) :=
  ((ask f ordinary k).bind View.owners).map Owners.payee

theorem equalTotals :
    deal beforeCash = deal substitute ∧
    lots beforeCash stock = lots substitute stock ∧
    Parts.inspect beforeCash stock = Parts.inspect substitute stock ∧
    cashAt beforeCash 84 = some 10 ∧ cashAt substitute 84 = some 20 ∧
    cashAt beforeCash 86 = some 20 ∧ cashAt substitute 86 = some 10 := by
  repeat' first | apply And.intro | rfl

theorem noRecovery :
    ¬∃ g : DealFile → List Lot → Report → Key → Option Person,
      ∀ f r, Parts.inspect f stock = some r →
        g (deal f) (lots f stock) r 84 = cashAt f 84 := by
  rintro ⟨g,h⟩
  let r : Report := ⟨⟨1,0,0⟩,⟨5,0,0⟩,20,5⟩
  have x := h beforeCash r rfl
  have y := h substitute r rfl
  rw [equalTotals.1,equalTotals.2.1,y] at x
  exact (by decide : cashAt substitute 84 ≠ cashAt beforeCash 84) x

def lastAct (d : Delivery) : File :=
  {beforeCash with log := [article,four,{one with act := {one.act with what := d}}]}
def wrongParty := lastAct {one.act.what with recipient := 11}
def relabel := lastAct {one.act.what with object := .service 6}
def replay : File :=
  {beforeCash with log := [shift one 1,{shift one 2 with act := { (shift one 2).act with uid := 8}}]}
def over : File :=
  let second := {shift four 3 with package := some 86, act := { (shift four 3).act with uid := 5}}
  {beforeCash with log := [article,four,second]}



theorem substitutions :
    Signed.read book (deal wrongParty) = some ⟨⟨1,0,0⟩,⟨4,1,0⟩,20,4⟩ ∧
    Signed.read book (deal relabel) = some ⟨⟨1,0,0⟩,⟨4,1,0⟩,20,4⟩ ∧
    Parts.inspect wrongParty stock = none ∧ Parts.inspect relabel stock = none ∧
    Parts.inspect (lastAct {one.act.what with giver := 21}) stock = none ∧
    Parts.inspect (lastAct {one.act.what with forKey := 3}) stock = none ∧
    Parts.inspect (lastAct {one.act.what with object := .money 2}) stock = none ∧
    Parts.inspect (lastAct {one.act.what with units := 0}) stock = none ∧
    Parts.inspect {beforeCash with log := [article,four,{one with package := none}]} stock = none ∧
    Parts.inspect {beforeCash with log := [article,four,{one with package := some 86}]} stock = none ∧
    Parts.inspect {beforeCash with log := [article,four,{one with package := some 99}]} stock = none ∧
    Parts.inspect {beforeCash with log := [article,four,{one with act := {one.act with deal := 9}}]}
      stock = none ∧
    Signed.read book (deal replay) = some ⟨⟨0,1,0⟩,⟨2,3,0⟩,10,2⟩ ∧
    Parts.inspect replay stock = none ∧
    Signed.read book (deal over) = some ⟨⟨1,0,0⟩,⟨5,0,3⟩,20,5⟩ ∧
    Parts.inspect over stock = none ∧ panel (atPos over 2) = panel fourOnly := by
  repeat' first | apply And.intro | rfl

theorem controls :
    Parts.inspect {fourOnly with s := seven} stock = none ∧
    Parts.inspect {fourOnly with cashOwner := 30} stock = none ∧
    Parts.inspect {fourOnly with startOwner := 30} stock = none ∧
    Parts.inspect {fourOnly with xs := book ++ book} stock = none ∧
    Parts.inspect fourOnly ⟨4,[(84,1)]⟩ = none ∧
    Parts.inspect fourOnly ⟨4,[(85,0)]⟩ = none ∧
    Parts.inspect fourOnly ⟨5,[(85,1)]⟩ = none ∧
    Parts.inspect {beforeCash with log := [article,four,{one with act := {one.act with uid := 3}}]}
      stock = none ∧
    Parts.inspect {beforeCash with log := [article,four,shift one 2]} stock = none ∧
    Parts.inspect {beforeCash with log := [article,one,four]} stock = none ∧
    Parts.inspect {beforeCash with log := [{article with act := {give with time := ⟨1,1⟩}}]}
      stock = none ∧
    Parts.inspect {beforeCash with log := [article,shift article 2]} stock = none ∧
    ask beforeCash ordinary 99 = none ∧
    Outstanding.check (fee terms) fourOnly.cut (deal fourOnly).events dueOne = some true ∧
    Outstanding.check (fee terms) fourOnly.cut (deal fourOnly).events startMoney = some false ∧
    Outstanding.check (fee terms) beforeCash.cut (deal beforeCash).events dueOne = some false ∧
    ask {beforeCash with log := [article,four,{one with forced := true}]} ordinary 85 =
      some ⟨some ⟨6,20,85,10⟩,none,none,[article,four,{one with forced := true}]⟩ := by
  repeat' first | apply And.intro | rfl

def service : Bond := ⟨3,7,1,.agreement,10,20,.doAct,.service 6,1⟩
def performed : Item Delivery := {give with what := {give.what with object := .service 6}}
def advice : Service.File :=
  ⟨Origin.both,[⟨1,none,.create service⟩],service,⟨1,1⟩,[performed],⟨2,1⟩⟩

theorem otherContract :
    Service.review {advice with cut := ⟨1,1⟩} 6 = some (⟨0,1,0⟩,[]) ∧
    Service.review advice 6 = some (⟨1,0,0⟩,[]) ∧
    Service.review {advice with acts := [give]} 6 = none ∧
    Service.review {advice with acts := [{performed with what :=
      {performed.what with object := .money 1}}]} 6 = none ∧
    Service.review {advice with texts := [⟨1,none,.create (transfer terms)⟩]} 6 = none ∧
    Service.review {advice with signs := {Origin.both with votes := [⟨10,1⟩]}} 6 = none ∧
    Parts.inspect {beforeCash with log := [⟨performed,none,false⟩,four,one]} stock = none := by
  repeat' first | apply And.intro | rfl


open Revision



def recorded (es : List Life.Event) : Integrated.Request :=
  let i : Revision.Input :=
    ⟨⟨⟨⟨8,10,20,30,40,5,true⟩,2,⟨1,8,1,1,.opened⟩ :: es⟩,some 2,OutsideRole.rules⟩,{},{}⟩
  Integrated.Tests.recorded i

def p4 : Life.Event := ⟨3,8,2,2,.paid 20 10 20 4⟩
def p1 : Life.Event := ⟨4,8,2,3,.paid 20 10 20 1⟩
def shared (q : Integrated.Request) (f : File) :=
  Ledger.together q Integrated.strict f stock ordinary .successive 84

def residue (q : Integrated.Request) :=
  (Integrated.evaluate q Integrated.strict).map fun z =>
    (z.answer.principal.book.cash,z.answer.principal.book.remaining)

theorem publicInput :
    residue (recorded [p4]) = .ok (4,1) ∧
    shared (recorded [p4]) fourOnly =
      .ok (some ⟨some ⟨6,20,84,10⟩,none,some dueOne,[article,four]⟩) ∧
    residue (recorded [p4,p1]) = .ok (5,0) ∧
    shared (recorded [p4,p1]) beforeCash =
      .ok (some ⟨some ⟨6,20,84,10⟩,none,none,[article,four,one]⟩) ∧
    shared (recorded [p4,p1]) substitute =
      .ok (some ⟨some ⟨6,20,84,20⟩,none,none,[article,{four with package := some 86},one]⟩) ∧
    shared (recorded [p4,p1]) fourOnly = .ok none ∧
    residue (recorded [p4,{p1 with id := 9}]) = .ok (5,0) ∧
    shared (recorded [p4,{p1 with id := 9}]) beforeCash = .ok none ∧
    shared (recorded [p4,p1]) relabel = .ok none := by
  repeat' first | apply And.intro | rfl

end Dogma.Sale.Parts.Tests
