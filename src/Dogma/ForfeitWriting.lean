import Dogma.ForfeitLedger
set_option autoImplicit false
namespace Dogma.Forfeit.Writing
open Obligations.Penalty (Tariff Clause)
inductive Form where | oral | signed | exchange | notarial deriving DecidableEq, Repr
structure Assent where
  byWhom : Person
  accepts : Bool
  deriving DecidableEq, Repr
structure Offer where
  debtor : Assent
  creditor : Assent
  subject : List (Bond × Trigger)
  main : Form
  form : Form
  separate : Bool
  tariff : Tariff
  other : Bool
  deriving DecidableEq

def agreed (a : Offer) (b : Bond) (g : Trigger) :=
  a.debtor.byWhom==b.debtor && a.creditor.byWhom==b.creditor &&
    a.debtor.accepts && a.creditor.accepts && decide ((b,g) ∈ a.subject)
def Assented (a : Offer) (b : Bond) (g : Trigger) :=
  a.debtor=⟨b.debtor,true⟩ ∧ a.creditor=⟨b.creditor,true⟩ ∧ (b,g) ∈ a.subject

theorem agreed_iff (a b g) : agreed a b g=true ↔ Assented a b g := by
  have eq (y : Assent) (who : Person) : y=⟨who,true⟩ ↔ y.byWhom=who ∧ y.accepts=true := by
    cases y; simp
  simp [agreed,Assented,eq,and_assoc,and_left_comm,and_comm]

inductive Reading where | author | citation deriving DecidableEq, Repr
inductive Decision where
  | notAgreed | invalid | void | barred | effective | unresolved | conflict
  deriving DecidableEq, Repr



def rule (v : Reading) (a : Offer) (b : Bond) (g : Trigger) (proof : Evidence) :=
  if !agreed a b g then Decision.notAgreed else
  match proof with
  | .conflict => .conflict
  | .unknown | .no => .unresolved
  | .yes =>
    if a.form==Form.oral then (if v==Reading.author then .void else .invalid)
    else if !a.other then .barred else .effective

def Valid (a : Offer) (b : Bond) (g : Trigger) :=
  Assented a b g ∧ a.form≠.oral ∧ a.other=true

theorem effective (v a b g p) : rule v a b g p=.effective ↔ Valid a b g ∧ p=.yes := by
  unfold Valid
  rw [← agreed_iff]
  cases z : agreed a b g <;> cases p <;> simp [rule,z]
  split <;> simp_all
  split <;> simp_all

theorem defect (v a b g) (k : Assented a b g) (p : a.form=.oral) :
    rule v a b g .yes = if v=.author then .void else .invalid := by
  simp [rule,(agreed_iff ..).mpr k,p]

theorem independent (v a b g main apart proof) :
    rule v {a with main:=main,separate:=apart} b g proof=rule v a b g proof := rfl



def samePaper (a : Offer) :=
  a.separate || a.main==a.form
theorem inside (a) (h : a.separate=false) : samePaper a=true ↔ a.main=a.form := by
  simp [samePaper,h]

def clause (a : Offer) (b : Bond) (g : Trigger) : Clause Key where
  debtId := b.key
  form := match a.form with
    | .oral => .oral
    | .exchange => .exchangeEstablishingWrittenAgreement
    | _ => .signedDocument
  agreedForThisBreach := agreed a b g
  otherwiseValid := a.other
  tariff := a.tariff

theorem transfer (a b g) :
    (clause a b g).instrument.recognizes b.key .contract=true ↔ Valid a b g := by
  cases h : a.form <;>
    simp [clause,Obligations.Penalty.Clause.instrument,Obligations.Security.Instrument.recognizes,
      Valid,h,agreed_iff,and_assoc]

theorem wanted (v a b g) :
    (clause a b g).instrument.recognizes b.key .contract=true ↔
    rule v a b g .yes=.effective := by
  simp [transfer,effective]

namespace Trials
open Redress
def sale := Cases.part
def loan := {sale with key:=70}
def office : Offer := ⟨⟨2,true⟩,⟨3,true⟩,[(sale,.delay),(loan,.quality)],
  .notarial,.signed,true,⟨5,0,none⟩,true⟩

def draft (format mainForm consent apart : Nat) :=
  {office with
    main:=if mainForm==1 then .notarial else .oral,
    form:=if format==0 then .oral else if format==1 then .signed else .exchange,
    creditor:=⟨3,consent==1⟩,separate:=apart==1}

def trigger (code : Nat) := if code==4 then Trigger.delay else Trigger.missing
def row (f m e c d : Nat) :=
  let a := draft f m c d
  let ok := rule .citation a sale (trigger e) .yes==Decision.effective
  [ok.toNat,if ok then a.tariff.fine else 0,
    (rule .citation a loan (trigger e) .yes==Decision.effective).toNat]

theorem proofs :
    rule .author (draft 0 1 1 1) sale .delay .yes=.void ∧
    rule .citation (draft 0 1 1 1) sale .delay .yes=.invalid ∧
    rule .author (draft 0 1 0 1) sale .delay .yes=.notAgreed ∧
    rule .citation office sale .delay .unknown=.unresolved ∧
    rule .citation office sale .delay .conflict=.conflict ∧
    rule .author {office with debtor:=⟨7,true⟩} sale .delay .yes=.notAgreed ∧
    rule .author {office with debtor:=⟨2,false⟩} sale .delay .yes=.notAgreed ∧
    rule .author office loan .quality .yes=.effective ∧
    rule .citation office loan .delay .yes=.notAgreed ∧
    rule .author office {sale with deal:=40} .delay .yes=.notAgreed ∧
    rule .citation {office with other:=false} sale .delay .yes=.barred ∧
    rule .author {office with form:=.notarial} sale .delay .yes=.effective ∧
    samePaper (draft 1 0 1 0)=false ∧ row 1 0 4 1 0=[1,5,0] ∧
    samePaper (draft 1 0 1 1)=true ∧ row 1 0 4 1 1=[1,5,0] ∧
    (balance sale ⟨20,0⟩ []).openAmount=1 := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Forfeit.Writing
