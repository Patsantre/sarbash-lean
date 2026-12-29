import Dogma.InKindSaleLaw

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Cession.InKindSale.Tests
open Exchange.Trials (clear defect f payIn)
open Cession.Trials (m)

def sale60 := f (.sale 1 60 ⟨7,1⟩) 100
def sold := {sale60 with right := {sale60.right with b := {sale60.right.b with object := .thing 91}}}
def gift := {sold with offer := .gift, assent := some .gift}
def give (q : Nat) (to_ := 6) : Item Delivery := ⟨93,17,⟨20,1⟩,⟨7,2,to_,.thing 91,q⟩⟩
def base : File := ⟨sold,clear,⟨21,1⟩,[],91,[give 40],false,.absent,0,false,false⟩
def previous := {base with goods := [give 40 3]}
def full := {base with goods := [give 100]}
def poor := {full with defect := true}
def refused := {base with goods := [],refusal := .debtor}
def promise : Paper := ⟨31,3,23,.thing 91,100,Warranty.Trials.receipt 50,true⟩
def loss (n : Nat) : Redress.Loss := ⟨88,17,7,6,2,⟨21,0⟩,true,1,n⟩
def proof (n : Nat) := Measure.assessed (loss n) true
def claim (n : Nat) (who := 3) := Answer.cash ⟨6,who,31,7,.money 1,n⟩
def inspect (x : File) (p : Option Paper := some promise) (v := Measure.unknown) :=
  (evaluate x p v).map fun r =>
    (r.received,r.missing,r.toSend,r.defect,r.refusal,r.proper,r.breach,r.price,r.surety)
def decision (x : File) (p := promise) (v := proof 85) :=
  (evaluate x (some p) v).map Report.surety


theorem witness : Admissible base ∧ Open base promise ∧ Proven base promise (loss 85) true ∧
    Admissible poor ∧ Open poor promise ∧ Admissible previous := by
  refine ⟨(admitted_iff ..).mp rfl,⟨(linked_iff ..).mp rfl,(failed_iff ..).mp rfl,rfl,
    by decide⟩,(proven_iff ..).mp rfl,(admitted_iff ..).mp rfl,
    ⟨(linked_iff ..).mp rfl,(failed_iff ..).mp rfl,rfl,by decide⟩,(admitted_iff ..).mp rfl⟩

theorem without :
    inspect base none = some (40,60,0,false,.absent,false,true,some 60,.noPromise) ∧
    inspect base none (proof 85) = inspect base none ∧
    inspect previous none = some (40,60,40,false,.absent,false,true,some 60,.noPromise) ∧
    inspect {previous with sent := 11} none =
      some (40,60,29,false,.absent,false,true,some 60,.noPromise) ∧
    inspect {previous with sent := 40} none =
      some (40,60,0,false,.absent,false,true,some 60,.noPromise) ∧
    inspect {previous with retain := true} none = inspect base none ∧
    decision previous = some (claim 50) ∧
    Redress.consequence (incident base) base.cut (loss 85) true =
      some ⟨88,17,7,.derived 7,2,6,.doAct,.money 1,85⟩ := by
  repeat' first | apply And.intro | rfl

theorem performance :
    inspect base = some (40,60,0,false,.absent,false,true,some 60,.unmeasured) ∧
    inspect {base with defect := true} = some (40,60,0,true,.absent,false,true,some 60,.unmeasured) ∧
    inspect full = some (100,0,0,false,.absent,true,false,some 60,.notTriggered) ∧
    inspect poor = some (100,0,0,true,.absent,false,true,some 60,.unmeasured) ∧
    decision full = some .notTriggered ∧
    decision poor promise .zero = some .noLoss ∧
    decision poor promise (proof 17) = some (claim 17) ∧
    fault poor = none ∧ fault refused = none ∧
    inspect refused = some (0,100,0,false,.debtor,false,true,some 60,.unmeasured) ∧
    inspect {refused with refusal := .absent} =
      some (0,100,0,false,.absent,false,true,some 60,.unmeasured) ∧
    decision refused = some (claim 50) ∧
    decision {refused with refusal := .lawful} = some .notTriggered ∧
    decision {refused with refusal := .byCreditor} = some .notTriggered ∧
    decision {base with cut := ⟨20,3⟩} = some .notTriggered := by
  repeat' first | apply And.intro | rfl

theorem amountAndParties :
    decision base = some (claim 50) ∧
    decision base promise (proof 17) = some (claim 17) ∧
    decision base promise (proof 50) = some (claim 50) ∧
    decision base {promise with text := {promise.text with cap := 0}} = some .excluded ∧
    decision base {promise with text := {promise.text with cap := 49}} = some (claim 49) ∧
    decision base {promise with text := {promise.text with cap := 100}} = some (claim 85) ∧
    decision base {promise with includesLoss := false} = some .excluded ∧
    decision base {promise with signer := 8, text := {promise.text with surety := 8}} =
      some (claim 50 8) ∧
    decision base {promise with text := {promise.text with surety := 8}} = some .checkPaper ∧
    decision base {promise with text := {promise.text with owedTo := 8}} = some .checkPaper ∧
    decision base {promise with text := {promise.text with forWhom := 8}} = some .checkPaper ∧
    decision base {promise with text := {promise.text with effective := false}} = some .checkPaper ∧
    decision base {promise with text := {promise.text with secured := 9}} = some .checkPaper ∧
    decision base {promise with text := {promise.text with source := 22}} = some .checkPaper ∧
    decision base {promise with text := {promise.text with basis := .injury}} = some .checkPaper ∧
    decision base {promise with text := {promise.text with transfer := 12}} = some .checkPaper ∧
    decision base {promise with text := {promise.text with deal := 22}} = some .checkPaper ∧
    decision base {promise with contract := 22} = some .checkPaper ∧
    decision base {promise with object := .thing 92} = some .checkPaper ∧
    decision base {promise with units := 40} = some .checkPaper := by
  repeat' first | apply And.intro | rfl

def check (l : Redress.Loss) := decision base promise (.assessed l true)
theorem independentLoss :
    check (loss 85) = some (claim 50) ∧
    check {loss 85 with victim := 3} = some .checkLoss ∧
    check {loss 85 with responsibleFor := 3} = some .checkLoss ∧
    check {loss 85 with obligation := 24} = some .checkLoss ∧
    check {loss 85 with currency := 2} = some .checkLoss ∧
    check {loss 85 with linked := false} = some .checkLoss ∧
    check {loss 85 with atTime := ⟨20,1⟩} = some .checkLoss ∧
    check {loss 85 with atTime := ⟨21,2⟩} = some .checkLoss ∧
    check {loss 85 with id := 7} = some .checkLoss ∧
    check {loss 85 with id := 24} = some .checkLoss ∧
    decision base promise (.assessed (loss 85) false) = some .checkLoss ∧
    decision base promise .zero = some .noLoss ∧
    decision base promise .unknown = some .unmeasured ∧
    Redress.assess (incident base) base.cut (loss 85) .unknown = .unknown ∧
    Redress.assess (incident full) full.cut (loss 85) .yes = .no := by
  repeat' first | apply And.intro | rfl

def tariff : Rate := ⟨debt base,1,⟨3,1⟩,true⟩
def byPrice := {base with conditional := true}
theorem price :
    matured base = some 60 ∧ matured byPrice = some 0 ∧
    matured {full with conditional := true} = some 60 ∧
    matured {poor with conditional := true} = some 0 ∧
    inspect byPrice none = some (40,60,0,false,.absent,false,true,some 0,.noPromise) ∧
    decision byPrice = decision base ∧ decision {base with sale := gift} = decision base ∧
    matured {base with sale := gift} = none ∧
    matured {base with prices := [payIn 17]} = some 43 ∧
    decision {base with prices := [payIn 17]} = decision base ∧
    quoteGap base tariff = some 180 ∧ quoteGap poor tariff = none ∧
    quoteGap base {tariff with perUnit := ⟨1,7⟩} = none ∧
    quoteGap base {tariff with applies := false} = none ∧
    priced base tariff (loss 60) true = none ∧
    priced base tariff (loss 180) true = some (proof 180) ∧
    (priced base tariff (loss 180) false).bind (fun v => decision base promise v) = some .checkLoss ∧
    (priced base tariff (loss 180) true).bind (fun v => decision base promise v) = some (claim 50) := by
  repeat' first | apply And.intro | rfl

def paid := {base with goods := [],prices := [payIn 37]}
def invalid := {paid with review := defect}
theorem title :
    fault paid = none ∧ decision paid = some (claim 50) ∧
    fault invalid = some ⟨m,6,3,.foundational 88,.invalid⟩ ∧
    (ledger invalid).map Exchange.Report.title = some (.invalid (.due 37 0)) ∧
    evaluate invalid none .unknown = none ∧
    (ledger {invalid with review := {defect with failure := .conflict}}).map Exchange.Report.title =
      some .conflict ∧
    (ledger {invalid with review := {defect with failure := .unknown}}).map Exchange.Report.title =
      some .pending ∧
    (ledger {invalid with review := {defect with contract := 25}}).map Exchange.Report.title =
      some .pending ∧
    decision {base with sale := {sold with assent := none}} = none := by
  repeat' first | apply And.intro | rfl

theorem malformed :
    decision {base with goods := [give 101]} = none ∧
    decision {base with goods := [give 0]} = none ∧
    decision {base with goods := [give 40 8]} = none ∧
    decision {base with goods := [give 40,give 40]} = none ∧
    decision {base with article := 92} = none ∧
    decision {base with goods := [{give 40 with time := m.date}]} = none ∧
    decision {base with goods := [{give 40 with time := ⟨20,2⟩}]} = none ∧
    decision {base with goods := [{give 40 with uid := m.id}]} = none ∧
    decision {base with prices := [{payIn 17 with uid := 93}]} = none ∧
    decision {previous with sent := 41} = none ∧
    decision {refused with defect := true} = none ∧
    decision {full with refusal := .debtor} = none ∧
    decision {base with sale := sale60} = none := by
  repeat' first | apply And.intro | rfl


def money40 : Item Delivery := ⟨93,17,⟨20,2⟩,⟨7,2,6,.money 1,40⟩⟩
def oldCash (p : Option Warranty.Cover) :=
  Exchange.Box.examine sale60 clear .list base.cut base.cut [payIn 60] [money40] [] p

theorem old :
    oldCash none = some (.actual 40 60 0) ∧
    oldCash (some (Warranty.Trials.receipt 60)) = some (.actual 40 60 60) ∧
    (change sold.right (Exchange.proposal sale60) base.cut true).map
      (fun z => (z.acquired.b.creditor,z.acquired.b.units,z.acquired.b.object)) =
        some (6,100,.thing 91) ∧
    Warranty.afterSale sold.right m sold.consent (some m.date) true none [] base.cut false = none ∧
    (Forward.audit sold.right m (.agreement sold.consent) true ⟨.writing,[],[]⟩
      (give 40 3) ⟨none,none⟩ .yes).map Forward.Account.stillToSend = some (some 40) ∧
    Warranty.secure m (some promise.text) 17 0 20 21 false = some 17 := by
  repeat' first | apply And.intro | rfl

theorem oldNatural :
    ∃ z, Personal.Promise.Natural.read (cover base promise) (principal base) base.cut base.goods
      ⟨.no,.no⟩ 1 (some 85) = some z ∧ z.account.openAmount = 60 ∧ z.special = none ∧
      z.usual = .known (some ⟨6,3,31,7,.money 1,50⟩) := by
  obtain ⟨a,j,w,_⟩ := witness
  obtain ⟨z,u,k,_,s,money⟩ := natural _ _ _ _ a j w rfl (by simp [base,give,sold,sale60,f,m])
  exact ⟨z,u,k,s,(money _).mpr rfl⟩



theorem noConversion :
    ¬ ∃ convert : Nat → Nat, ∀ n : Nat, 0 < n →
      decision base promise (proof n) = some (claim (convert (gap base))) := by
  rintro ⟨convert,u⟩
  have eq := (u 17 (by decide)).trans (u 85 (by decide)).symm
  change some (claim 17) = some (claim 50) at eq
  have neq : some (claim 17) ≠ some (claim 50) := by decide
  exact neq eq



theorem aboveGap :
    ∃ p, decision base p (proof 85) = some (claim 85) ∧ gap base < 85 ∧
      decision poor p (proof 85) = some (claim 85) ∧ gap poor = 0 ∧
      decision poor p .unknown = some .unmeasured := by
  refine ⟨{promise with text := {promise.text with cap := 100}},rfl,?_,rfl,rfl,rfl⟩
  change 60 < 85
  decide

theorem oneChange :
    ∃ z, evaluate previous none (proof 17) = some z ∧ z.toSend = 40 ∧
      z.surety = .noPromise ∧
      evaluate previous (some promise) (proof 17) = some {z with surety := claim 17} := by
  exact ⟨_,rfl,rfl,rfl,rfl⟩

def paidAt (n : Nat) := {base with prices := [{payIn n with time := m.date}]}
theorem onPayment :
    atSigning base false none .unknown = evaluate base none .unknown ∧
    atSigning base true none .unknown = none ∧
    atSigning (paidAt 59) true none .unknown = none ∧
    (atSigning (paidAt 60) true none .unknown).map Report.missing = some 60 ∧
    atSigning {base with prices := [payIn 60]} true none .unknown = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.InKindSale.Tests
