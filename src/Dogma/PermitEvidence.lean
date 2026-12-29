import Dogma.CurrencyReceiptTrials



set_option autoImplicit false
namespace Dogma.Currency.Receipt

inductive Earlier where
  | plan
  | actual (entry : Posted)
  deriving DecidableEq, Repr

inductive Check where
  | notReceived | unverified | mismatch | contradiction | recorded (a : Account)
  deriving DecidableEq, Repr

def sameQuestion (c : Case) (p : Scope) (x y : Posted) :=
  x=y ∧ c.permit.source=p.finding.source ∧ c.permit.kind=p.finding.kind ∧
  c.permit.foreignId=p.finding.foreignId ∧ c.permit.event=p.finding.event
instance (c p x y) : Decidable (sameQuestion c p x y) := by unfold sameQuestion;infer_instance

def consistent (q : Permit) :=
  q.situation.allows true && q.procedure.allows true && q.conditions.allows true

def Compatible (r : Earlier) (c : Case) (p : Scope) (g : Posted) :=
  match r with
  | .plan => True
  | .actual x => sameQuestion c p x g ∧ c.permit.situation.allows true=true ∧
      c.permit.procedure.allows true=true ∧ c.permit.conditions.allows true=true

def assess (r : Earlier) (v : Force) (c : Case) (p : Scope) (w : Option Posted) :=
  match w with
  | none => Check.notReceived
  | some g =>
    match verify v c p (some g) with
    | none => .unverified
    | some z =>
      match r with
      | .plan => .recorded z
      | .actual x =>
        if sameQuestion c p x g then
          if consistent c.permit then .recorded z else .contradiction
        else .mismatch

def bothAnswers (i : Interpretation) (t : Table) (r : Earlier) (v : Force)
    (c : Case) (p : Scope) (w : Option Posted) :=
  (calculate .inRussia i t c,assess r v c p w)

theorem reconciled (r v c p g a) :
    assess r v c p (some g) = .recorded a ↔
      verify v c p (some g)=some a ∧ Compatible r c p g := by
  unfold assess
  cases h : verify v c p (some g) with
  | none => simp [h]
  | some z =>
    cases r with
    | plan => simp [h,Compatible]
    | actual x =>
      by_cases j : sameQuestion c p x g
      · have cc : Compatible (.actual x) c p g ↔ consistent c.permit=true := by
          simp [Compatible,consistent,j,and_assoc]
        by_cases k : consistent c.permit=true <;> simp [h,cc,k,j]
      · simp [h,j,Compatible]

theorem receipt_iff (i t r v c p w first a) :
    bothAnswers i t r v c p w = (first,.recorded a) ↔
    calculate .inRussia i t c = first ∧
      ∃ g x f, w=some g ∧ Accepted v c p g x f ∧
        Balances c.n g.transfer.what.units a ∧ Compatible r c p g := by
  cases w with
  | none => simp [bothAnswers,assess]
  | some g =>
    simp [bothAnswers,reconciled,verify_iff,and_assoc]

theorem rejected (v c p g a x)
    (h : verify v c p (some g)=some a) (same : sameQuestion c p x g) :
    assess (.actual x) v c p (some g)=.contradiction ↔
      c.permit.situation.allows true=false ∨ c.permit.procedure.allows true=false ∨
        c.permit.conditions.allows true=false := by
  cases m : c.permit.situation.allows true <;> cases n : c.permit.procedure.allows true <;>
    cases l : c.permit.conditions.allows true <;> simp [assess,h,same,consistent,m,n,l]

theorem priorEvidence :
    bothAnswers .fields price .plan .suggested (within .no) directScope (some paid) =
      (.restricted .no,.recorded (settle 10 10)) ∧
    bothAnswers .fields price (.actual paid) .suggested (within .no) directScope (some paid) =
      (.restricted .no,.contradiction) ∧
    bothAnswers .fields price (.actual paid) .suggested (within .unknown) directScope (some paid) =
      (.restricted .unknown,.recorded (settle 10 10)) ∧
    assess (.actual paid) .required (within .conflict) directScope (some paid)=.contradiction ∧
    assess (.actual paid) .suggested native directScope none=.notReceived ∧
    assess (.actual paidByDoc) .suggested native directScope (some paid)=.mismatch ∧
    assess (.actual {paid with transfer:=entry 2 8 9}) .suggested native directScope
      (some paid)=.mismatch ∧
    assess (.actual {paid with transfer:=entry 2 10 8}) .suggested native directScope
      (some paid)=.mismatch ∧
    assess (.actual paid) .suggested {native with permit:={native.permit with source:=.underLaw}}
      directScope (some paid)=.mismatch ∧
    assess .plan .suggested viaLaw directScope (some paid)=.recorded (settle 10 10) ∧
    assess .plan .required viaLaw directScope (some paid)=.unverified ∧
    assess (.actual paidByDoc) .required viaLaw docScope (some paidByDoc)=.recorded (settle 10 10) := by
  decide
end Dogma.Currency.Receipt
