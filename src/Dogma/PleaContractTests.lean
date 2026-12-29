import Dogma.PleaContractLimit
import Dogma.CessionShipmentTests



set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
namespace Dogma.Cession.PleaContract.Tests
open Shipment.Tests (goods wire further ledger box cut)
open Cession.Trials (m)
open Mail.Trials (inbox letter changeOf)

def price : Right :=
  ⟨⟨7,17,21,.agreement,2,3,.doAct,.money 1,100⟩,.ordinary,⟨⟨7,2⟩,none,none⟩⟩
def lot : Bond := ⟨8,17,21,.agreement,3,2,.doAct,.thing 91,100⟩
def terms : Contract :=
  ⟨price,⟨lot,true,false,false,[]⟩,1,true,⟨1,0⟩,⟨4,1⟩,.yes⟩
def requested : Item Bond :=
  ⟨41,17,⟨7,4⟩,⟨7,17,21,.agreement,2,6,.doAct,.money 1,100⟩⟩

def f := {Shipment.Tests.file with available := ⟨6,2⟩}
def story : Story :=
  ⟨terms,f,box,ledger,[30,31],.yes,some cut,.no,requested,2,cut⟩

theorem possible : story.Facts := (Story.check_iff ..).mp rfl

theorem example_limits :
    story.assess .basis = some ⟨60,60,40,40,0⟩ ∧
    story.assess .held = some ⟨60,60,0,0,40⟩ := by
  exact ⟨rfl,rfl⟩

theorem exactBoundary (n : Nat) (pos : 0 < n) :
    ((∃ r, story.assess .basis = some r ∧ n ≤ r.remaining) ↔ n ≤ 40) ∧
    ¬(∃ r, story.assess .held = some r ∧ n ≤ r.remaining) := by
  simp [example_limits.1, example_limits.2, Nat.ne_of_gt pos]

theorem linked :
    Story.Outcome story .basis ⟨60,60,40,40,0⟩ ∧
    Story.Outcome story .held ⟨60,60,0,0,40⟩ ∧
    Received requested.what f.submitted ledger.fromDebtor 0 ∧
    Dogma.Exchange.Batch.protect .author .abandon story.order ⟨60,60⟩ cut = .fixed 40 :=
  ⟨(Story.assess_iff ..).mp example_limits.1, (Story.assess_iff ..).mp example_limits.2,
    possible.noEarlierPayment, (Story.batch_limits example_limits.1 (.inl rfl)).2⟩


def beforePayment := {story with cut := f.submitted, ledger := {ledger with fromDebtor := []}}
def withPayment (xs : Exchange.Entries) :=
  {story with ledger := {ledger with fromDebtor := xs}}

theorem payments :
    beforePayment.assess .basis = some ⟨60,0,40,40,60⟩ ∧
    beforePayment.assess .held = some ⟨60,0,0,0,100⟩ ∧
    (withPayment [further 59]).assess .basis = some ⟨60,59,40,40,1⟩ ∧
    (withPayment [further 61]).assess .basis = some ⟨60,61,40,39,0⟩ ∧
    (withPayment [further 100]).assess .basis = some ⟨60,100,40,0,0⟩ ∧
    (withPayment [further 101]).assess .basis = none ∧
    ({story with ledger := {ledger with forSale := []}} : Story).assess .basis =
      story.assess .basis := by
  repeat' first | apply And.intro | rfl

def available (d : Moment) := {story with f := {f with available := d}}
def notified (ls : List Mail.Letter) := {story with box := inbox ls}
def notice := letter m 3 6 1

theorem time :
    (available ⟨6,1⟩).assess .held = some ⟨60,60,40,40,0⟩ ∧
    (available ⟨6,1⟩).assess .basis = story.assess .basis ∧
    (story.learnAt ⟨6,0⟩).assess .held = some ⟨60,60,0,0,40⟩ ∧
    ((available ⟨6,1⟩).learnAt ⟨8,1⟩).assess .held = some ⟨60,60,40,40,0⟩ ∧
    (story.learnAt ⟨8,2⟩).assess .basis = none ∧
    (story.learnAt ⟨4,0⟩).assess .basis = none ∧
    (available ⟨8,2⟩).assess .basis = none ∧
    (notified [letter m 3 6 2]).assess .held = some ⟨60,60,40,40,0⟩ ∧
    (notified [letter m 3 6 2,notice]).assess .held = some ⟨60,60,0,0,40⟩ ∧
    (notified []).assess .basis = none ∧
    (notified [{notice with sent := ⟨6,2⟩}]).assess .basis = none ∧
    (notified [{notice with addressed := 6}]).assess .basis = none ∧
    (notified [{notice with about := {m with deal := 18}}]).assess .basis = none := by
  repeat' first | apply And.intro | rfl



def single (n : Nat) (slot : Nat := 1) :=
  { (available ⟨6,slot⟩) with ledger := ⟨[goods 81 3 n],[],[]⟩, acceptedPieces := [81] }

theorem review_cases :
    (single 60).assess .held = some ⟨60,0,40,40,60⟩ ∧
    (single 60 2).assess .held = some ⟨60,0,0,0,100⟩ ∧
    (single 60 2).assess .basis = some ⟨60,0,40,40,60⟩ ∧
    (single 99).assess .held = some ⟨99,0,1,1,99⟩ ∧
    (single 100).assess .held = some ⟨100,0,0,0,100⟩ ∧
    (single 101).assess .held = none := by
  repeat' first | apply And.intro | rfl

def target (k : Deal) := {price with b := {price.b with deal := k}}
def move (k : Deal) := {m with deal := k}
def old (k : Deal) (p : Defence.Plea) :=
  Defence.file .notified .held (target k) (inbox [letter (move k) 3 6 1])
    [changeOf (move k)] p 6 f.submitted cut
def fresh (k : Deal) (p : Bound) :=
  file .held (target k) (inbox [letter (move k) 3 6 1])
    [changeOf (move k)] p 6 f.submitted cut
def p17 : Bound := ⟨price,Shipment.plea Shipment.Tests.file (single 60).ledger⟩

theorem counterexample :
    old 17 p17.point = some true ∧ old 18 p17.point = some true ∧
    old 17 {p17.point with key := 8} = some false ∧
    old 17 {p17.point with against := 4} = some false ∧
    old 17 {p17.point with proved := false} = some false ∧
    fresh 17 p17 = some true ∧ fresh 18 p17 = none ∧
    fresh 17 {p17 with origin := {price with b := {price.b with source := 22}}} = none ∧
    fresh 17 {p17 with origin := {price with b := {price.b with object := .money 2}}} = none ∧
    fresh 17 {p17 with point := {p17.point with debtor := 6}} = none ∧
    fresh 17 {p17 with point := {p17.point with proved := false}} = some false := by
  repeat' first | apply And.intro | rfl



def shifted (k : Deal) :=
  let sale := {f.sale with right := target k, m := move k}
  let demand := {requested with deal := k, what := {requested.what with deal := k}}
  let relabel := fun (x : Item Delivery) => {x with deal := k}
  let log := {ledger with goods := ledger.goods.map relabel, fromDebtor := ledger.fromDebtor.map relabel}
  {story with
    f := {f with sale := sale}
    box := inbox [letter (move k) 3 6 1]
    ledger := log
    demand := demand}

def contract18 := {terms with price := target 18, goods := {terms.goods with debt := {lot with deal := 18}}}
def other := {shifted 18 with terms := contract18}

theorem both_deals :
    (shifted 17) = story ∧
    Shipment.defence (shifted 18).f (shifted 18).box (shifted 18).ledger .basis cut = some 40 ∧
    (shifted 18).assess .basis = none ∧ other.assess .basis = story.assess .basis ∧
    other.point.point = story.point.point ∧ other.point.origin ≠ story.point.origin := by
  repeat' first | apply And.intro | rfl | decide

theorem lost_origin :
    ¬∃ g : Defence.Plea → Option Bool, ∀ p, g p.point = fresh 17 p := by
  rintro ⟨g,h⟩
  have a : g p17.point = some true := h p17
  have b : g p17.point = none := h {p17 with origin := target 18}
  rw [a] at b
  contradiction

def changeLot (b : Bond) := {story with terms := {terms with goods := {terms.goods with debt := b}}}
def changeDemand (b : Bond) := {story with demand := {requested with what := b}}
def arrivals (xs : Exchange.Entries) := {story with ledger := {ledger with goods := xs}}
def a := goods 30 2 35
def b := goods 31 3 25
def pay := further 60

theorem contract_controls :
    (changeLot {lot with deal := 18}).assess .basis = none ∧
    (changeLot {lot with source := 22}).assess .basis = none ∧
    (changeLot {lot with basis := .injury}).assess .basis = none ∧
    (changeLot {lot with units := 60}).assess .basis = none ∧
    (changeLot {lot with key := 9}).assess .basis = none ∧
    (changeLot {lot with object := .thing 92}).assess .basis = none ∧
    (changeLot {lot with creditor := 6}).assess .basis = none ∧
    (changeLot {lot with debtor := 6}).assess .basis = none ∧
    {story with f := {f with interlocked := false}}.assess .basis = none ∧
    {story with terms := {terms with unitPrice := 2}}.assess .basis = none ∧
    {story with terms := {terms with divisiblePrice := false}}.assess .basis = none ∧
    {story with terms := {terms with ordinaryRule := .unknown}}.assess .basis = none ∧
    {story with terms := {terms with deliveryDue := ⟨4,2⟩}}.assess .basis = none := by
  repeat' first | apply And.intro | rfl



theorem missing_entry :
    Shipment.defence f box (arrivals [a]).ledger .basis cut = some 65 ∧
    (arrivals [a]).assess .basis = none ∧
    {story with acceptedPieces := [30,31,31]}.assess .basis = none ∧
    {arrivals [a] with acceptedPieces := [30]}.assess .basis = some ⟨35,60,65,40,0⟩ := by
  repeat' first | apply And.intro | rfl

theorem goods_controls :
    (arrivals [a,{b with deal := 18}]).assess .basis = none ∧
    (arrivals [a,{b with uid := 30}]).assess .basis = none ∧
    (arrivals [a,{b with time := ⟨4,2⟩}]).assess .basis = none ∧
    (arrivals [a,{b with time := ⟨4,1⟩}]).assess .basis = some ⟨60,60,40,40,0⟩ ∧
    (arrivals [a,{b with what := {b.what with object := .thing 92}}]).assess .basis = none ∧
    (arrivals [a,{b with what := {b.what with forKey := 7}}]).assess .basis = none ∧
    (arrivals [a,{b with what := {b.what with recipient := 6}}]).assess .basis = none ∧
    (arrivals [a,{b with what := {b.what with giver := 6}}]).assess .basis = none ∧
    {story with acceptedPieces := [30]}.assess .basis = none ∧
    {story with confirmed := .unknown}.assess .basis = none ∧
    {story with completeThrough := none}.assess .basis = none ∧
    {story with completeThrough := some ⟨8,1⟩}.assess .basis = none ∧
    {story with furtherPossible := .yes}.assess .basis = none ∧
    {story with furtherPossible := .unknown}.assess .basis = none ∧
    {story with furtherPossible := .conflict}.assess .basis = none := by
  repeat' first | apply And.intro | rfl

theorem participants :
    (changeDemand {requested.what with creditor := 3}).assess .basis = none ∧
    (changeDemand {requested.what with units := 60}).assess .basis = none ∧
    {story with demand := {requested with deal := 18}}.assess .basis = none ∧
    {story with demand := {requested with time := ⟨7,1⟩}}.assess .basis = none ∧
    {story with demand := {requested with time := f.submitted}}.assess .basis = none ∧
    {story with author := 3}.assess .basis = none ∧
    (withPayment [{pay with deal := 18}]).assess .basis = none ∧
    (withPayment [{pay with time := f.submitted}]).assess .basis = none ∧
    (withPayment [{pay with time := ⟨10,1⟩}]).assess .basis = none ∧
    (withPayment [{pay with uid := 30}]).assess .basis = none ∧
    (withPayment [{pay with what := {pay.what with recipient := 3}}]).assess .basis = none ∧
    (withPayment [{pay with what := {pay.what with giver := 3}}]).assess .basis = none ∧
    (withPayment [{pay with what := {pay.what with object := .money 2}}]).assess .basis = none := by
  repeat' first | apply And.intro | rfl

def priceDue (d : Moment) :=
  let r := {price with terms := {price.terms with due := d}}
  {story with terms := {terms with price := r}, f := {f with sale := {f.sale with right := r}}}

theorem chronology :
    Shipment.checked (priceDue ⟨0,9⟩).f box ledger cut = true ∧
    (priceDue ⟨0,9⟩).assess .basis = none ∧
    (priceDue ⟨1,0⟩).assess .basis = some ⟨60,60,40,40,0⟩ ∧
    (priceDue ⟨7,4⟩).assess .basis = some ⟨60,60,40,40,0⟩ ∧
    (priceDue ⟨7,5⟩).assess .basis = none := by
  repeat' first | apply And.intro | rfl



theorem threshold (slot n : Nat) (v : Defence.Reading) (pos : 0 < n) :
    (∃ r, (available ⟨6,slot⟩).assess v = some r ∧ n ≤ r.remaining) ↔
      (v = .basis ∨ slot ≤ 1) ∧ n ≤ 40 := by
  have dates : Defence.arrivals story.box [story.f.sale.m] story.f.submitted = [⟨6,1⟩] := rfl
  have atNotice : Before story.box story.f.sale.m story.f.submitted ⟨6,slot⟩ ↔ slot ≤ 1 := by
    rw [← before_iff, dates]
    simp [Moment.through_iff]
  have fromDue : story.f.deliveryDue.through ⟨6,slot⟩ = true := rfl
  have toFiling : (Moment.mk 6 slot).through story.f.submitted = true := rfl
  have quantity : story.taken = 60 := rfl
  have payment : story.paid = 60 := rfl
  have agreed : story.nominal = 100 := rfl
  change (∃ r, (story.dated ⟨6,slot⟩ story.f.learned).assess v = some r ∧ n ≤ r.remaining) ↔ _
  rw [Story.availability_iff possible _ _ _ pos]
  simp only [fromDue,toFiling,atNotice,quantity,payment,agreed,true_and,and_self]
  have unitPrice : 60 + n ≤ 100 ↔ n ≤ 40 := by omega
  rw [unitPrice]

end Dogma.Cession.PleaContract.Tests
