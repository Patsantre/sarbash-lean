import Dogma.HistoryBenefitsCharges
import Dogma.PledgeTrials
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000
namespace Dogma.Personal.Transfer.HistoryBenefits.Tests
open Comparison.Tests (deal)
open Redress.Fault.Trials (day file no yes)
open Forfeit.Law.File (Page)

def principal (n : Nat) : Collateral.Case :=
  ⟨.literal,credit n,⟨100,0,0,0,0⟩,⟨n,0,0,0,0⟩,[],whenPaid⟩

def pact := Material.written (deal 101) .yes
def statute : Material := .statute ⟨loan 7 100,.delay,⟨0,101,none⟩,.no⟩
def view (b : Collateral.Case) (m := pact) :=
  (acquire b m).map fun s =>
    (s.right.held,s.right.successor.units,s.right.successor.creditor,
      s.delay.map fun v => (v.origin,v.tariff.scaledAt s.right.successor.units))

theorem boundary :
    Forfeit.Writing.rule .citation (deal 101) (credit 99).primary.b .delay .yes=.effective ∧
    Comparison.Tests.price (deal 101) .yes 99=none ∧ Comparison.Tests.price (deal 101) .yes 100=some (2,10100) ∧
    legacy (principal 99) (deal 101) .yes=none ∧
    benefit (principal 99) (deal 101) .yes=
      some ⟨{loan 7 99 with creditor:=2},⟨0,101,none⟩⟩ ∧
    benefit (principal 100) (deal 101) .yes=legacy (principal 100) (deal 101) .yes ∧
    view (principal 99)=some (1,99,2,some (.contract,9999)) ∧
    view (principal 100)=some (0,100,2,some (.contract,10100)) ∧
    view (principal 99) statute=some (1,99,2,some (.statute,9999)) ∧
    view (principal 99) .bare=some (1,99,2,none) := by
  repeat' first | apply And.intro | rfl

def replace (b : Collateral.Case) (f : Fund) := {b with payment:=f}
def bad := {deal 101 with subject:=[(loan 7 100,.delay),(loan 7 99,.delay)]}
def noPledge := replace (principal 99) {credit 99 with
  primary:={(credit 99).primary with terms:=⟨⟨1,0⟩,some 10,none⟩}}

theorem boundaries :
    view (principal 0)=none ∧ view (principal 101)=none ∧
    view {principal 99 with cut:=⟨2,0⟩}=none ∧
    view (principal 99) (.written (deal 101) .unknown)=none ∧
    view (principal 100) (.written (deal 101) .conflict)=none ∧
    view (principal 99) (.written {deal 101 with form:=.oral,main:=.oral} .yes)=none ∧
    view (principal 99) (.written {deal 101 with creditor:=⟨2,true⟩} .yes)=none ∧
    view (principal 99) (.written {deal 101 with subject:=[(loan 8 100,.delay)]} .yes)=none ∧
    view (principal 99) (.statute ⟨loan 7 100,.quality,⟨0,101,none⟩,.no⟩)=none ∧
    view (principal 99) (.statute ⟨loan 7 99,.delay,⟨0,101,none⟩,.no⟩)=none ∧
    view {principal 99 with clauses:=[Exceptions.pd .security]}=none ∧
    view {principal 99 with clauses:=[Exceptions.pd .title]}=none ∧
    view noPledge=view (principal 99) ∧
    (legacy (principal 100) bad .yes).isSome=true ∧ benefit (principal 100) bad .yes=none := by
  repeat' first | apply And.intro | rfl

def wire (n : Nat) (limit := 100) : Wire :=
  ⟨{Promise.Window.names with
      catalogue:=[loan 7 100]
      guaranty:={bank with scope:=.specified 7,totalPaymentLimit:=some limit}},
    Promise.Window.owed {old with debt:=loan 7 100},⟨⟨3,1⟩,some 10,some 9⟩,
    ⟨3,2⟩,day 7,⟨5,11,⟨3,3⟩,⟨100,2,1,.money 1,n⟩⟩⟩

def missed (care : Redress.Fault.Finding) : Redress.Fault.File :=
  {file false care care 6 with breach:=⟨loan 7 100,day 4,.missing⟩}

def market (price : Nat) (cash := 10000) : Market := ⟨⟨9,7,3⟩,100,price,cash⟩
def showRun (h : Wire) (f : Redress.Fault.File) (g : Market) (m := pact) :=
  (run h m f g).map fun (w,y) =>
    (w.excessP,y.share.right.held,y.share.right.successor.units,
      y.sale.interest.fresh,y.sale.toOld,y.sale.toNew,y.accrued,y.before,y.after)

theorem last_unit :
    showRun (wire 99) (missed no) (market 1)=[(0,1,99,99,1,0,9999,0,9999)] ∧
    showRun (wire 100) (missed no) (market 1)=[(0,0,100,100,0,1,10100,10000,10000)] := by
  constructor <;> rfl

theorem constrained :
    showRun (wire 100 99) (missed no) (market 1)=[(1,1,99,99,1,0,9999,0,9999)] ∧
    showRun (wire 99) (missed no) (market 2 10001)=[(0,1,99,99,1,1,9999,1,9999)] ∧
    showRun (wire 99) (missed no) (market 0 20000)=[(0,1,99,99,0,0,9999,9999,9999)] ∧
    showRun (wire 99) (missed no) (market 1) .bare=[(0,1,99,99,1,0,0,0,0)] ∧
    showRun (wire 99) (missed no) (market 1) statute=[(0,1,99,99,1,0,9999,0,9999)] ∧
    showRun (wire 99) (missed yes) (market 1)=[(0,1,99,99,1,0,0,0,0)] := by
  repeat' first | apply And.intro | rfl



def fixed := {deal 0 with tariff:=⟨5,0,none⟩}

theorem attempt :
    fixed.tariff.scaledAt 99+fixed.tariff.scaledAt 1≠fixed.tariff.scaledAt 100 ∧
    view (principal 99) (.written fixed .yes)=some (1,99,2,some (.contract,50000)) ∧
    showRun (wire 99) (missed no) (market 1) (.written fixed .yes)=[] ∧
    showRun (wire 99) {missed no with close:=some (day 8)} (market 1)=[] ∧
    showRun (wire 99) {missed no with breach:=⟨loan 8 100,day 4,.missing⟩} (market 1)=[] ∧
    showRun (wire 99) {missed no with breach:=⟨loan 7 100,⟨3,3⟩,.missing⟩} (market 1)=[] ∧
    showRun (wire 99) (missed no) {market 1 with lien:=⟨9,7,2⟩}=[] ∧
    showRun (wire 99) (missed no) {market 1 with lien:=⟨9,8,3⟩}=[] ∧
    showRun (wire 99) (missed no) {market 1 with lien:=⟨9,7,0⟩}=
      [(0,1,99,99,1,0,9999,0,9999)] := by
  repeat' first | apply And.intro | rfl | decide

def cashOnly (m : Material) (n : Nat) :=
  (recovery {noPledge with cut:=day 7} m (missed no) n).map fun (s,bill,top) =>
    (s.right.held,bill,top,waitForPayment s.right.held n bill)

theorem competition :
    cashOnly pact 9999=some (1,9999,0,0) ∧
    cashOnly pact 10000=some (1,9999,0,0) ∧
    cashOnly pact 10001=some (1,9999,1,0) ∧
    cashOnly statute 19999=some (1,9999,9999,0) ∧
    cashOnly .bare 19999=some (1,0,0,0) ∧
    cashOnly (.written (deal 101) .unknown) 19999=none ∧
    waitForPayment 0 10000 9999=9999 := by
  repeat' first | apply And.intro | rfl

def wrong : Wire :=
  let h := wire 99
  {h with receipt:={h.receipt with what:={h.receipt.what with recipient:=3}}}

def rival (h : Wire) (v : Construction) :=
  (fromWire {h with receipt:={h.receipt with time:=day 5}} pact).map fun p => position v p.2 8 3

theorem different :
    rival wrong .law=none ∧
    rival (wire 99) .law=some ⟨99,(7,some 9,some 10),.agreement,
      some ⟨.contract,⟨0,101,none⟩⟩,3⟩ ∧
    rival (wire 99) .substitute=some ⟨99,(8,none,none),.recourse,none,5⟩ ∧
    rival (wire 100) .substitute=some ⟨100,(8,none,none),.recourse,none,5⟩ := by
  repeat' first | apply And.intro | rfl

def ten : Collateral.Case :=
  let b := Collateral.Trial.ten
  {b with payment:={b.payment with secured:=b.payment.primary.b},cut:=day 7}
def five := {deal 101 with subject:=[(loan 7 10,.delay)]}
def exampleSale (coverage : Nat) :=
  (reports ten (.written five .yes) {missed no with breach:=⟨loan 7 10,day 4,.missing⟩}
    ⟨⟨9,7,3⟩,coverage,6,10000⟩).map (fun y => (y.sale.toOld,y.sale.toNew,y.sale.unused))

theorem book_example :
    exampleSale 10=[(5,1,0)] ∧ (3,3,0) ∉ exampleSale 10 ∧
    (exampleSale 6).length=5 ∧ (1,0,5) ∈ exampleSale 6 ∧ (5,1,0) ∈ exampleSale 6 ∧
    (1,5,0) ∉ exampleSale 6 := by
  repeat' first | apply And.intro | rfl | decide


def justPenalty : Collateral.Case :=
  {principal 100 with claim:=⟨0,0,100,0,0⟩,paid:=⟨0,0,100,0,0⟩}

theorem wrong_component :
    (legacy justPenalty (deal 101) .yes).isSome=true ∧
    acquire justPenalty pact=none ∧ benefit justPenalty (deal 101) .yes=none := by
  repeat' first | apply And.intro | rfl



def bare : Page :=
  ⟨.citation,⟨none,none,.established,day 0,none,1⟩,
    ⟨loan 7 100,day 1,[],[]⟩,⟨missed no,100,true⟩,day 7⟩
def byPact := {bare with papers:={bare.papers with draft:=some (deal 700)}}
def byAct := {bare with papers:={bare.papers with law:=some ⟨loan 7 100,.delay,⟨0,700,none⟩,.no⟩}}
def fee (n : Nat) : Fund :=
  let b : Bond := ⟨8,11,7,.derived 7,0,1,.doAct,.money 1,7⟩
  let t := day 8
  ⟨{bank with covers:=Volume.sanction,scope:=.specified 8},true,
    ⟨b,.ordinary,⟨day 7,none,none⟩⟩,⟨100,11,8,0,1,2,t⟩,
    ⟨100,⟨5,11,t,⟨8,2,1,.money 1,n⟩⟩,n⟩,0,b⟩

def only (x : Page) (f : Fund) :=
  (Charges.transfer x f (day 8)).map fun (v,z) =>
    (v.origin,z.successor.key,z.successor.basis,z.held,z.successor.units)

theorem penalty_only :
    Charges.charge byAct=some (some ⟨.statute,⟨0,700,none⟩⟩,7) ∧
    Charges.charge byPact=some (some ⟨.contract,⟨0,700,none⟩⟩,7) ∧
    Charges.charge bare=some (none,0) ∧
    only byAct (fee 6)=some (.statute,8,.derived 7,1,6) ∧
    only byPact (fee 6)=some (.contract,8,.derived 7,1,6) ∧
    only byAct (fee 7)=some (.statute,8,.derived 7,0,7) ∧
    only byPact (fee 7)=some (.contract,8,.derived 7,0,7) ∧
    only bare (fee 7)=none ∧ only byAct (fee 8)=none ∧
    only byPact {fee 7 with i:={(fee 7).i with covers:=Volume.debt}}=none ∧
    only byAct {fee 7 with secured:=loan 7 100}=none := by
  repeat' first | apply And.intro | rfl

theorem negative :
    Charges.charge {byPact with papers:={byPact.papers with proof:=.openForm}}=none ∧
    Charges.charge {byPact with papers:={byPact.papers with draft:=some (deal 101)}}=none ∧
    Charges.charge {byAct with incident:={byAct.incident with base:=99}}=none ∧
    Charges.charge {byAct with incident:={byAct.incident with file:=missed yes}}=none ∧
    Charges.charge {byAct with papers:={byAct.papers with draft:=some (deal 700)}}=none ∧
    Charges.transfer {byAct with asOf:=day 9} (fee 7) (day 9)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.HistoryBenefits.Tests
