import Dogma.GuaranteeMonthly
import Dogma.GuaranteeTrigger
import Dogma.GuaranteeAppearance





set_option autoImplicit false
namespace Dogma.Guarantee.ExternalThree
open Autonomy (Origin)
open Autonomy.Pleas (Plea observed closed Consistent)



structure Link where
  fact : Key
  bond : Bond
  due : Moment
  receipts : List (Item Dogma.Delivery)

def Link.plea (l : Link) (o : Origin) (t : Moment) : Plea :=
  ⟨l.fact,o,l.bond.deal,Autonomy.Monthly.absent l.bond l.due t l.receipts,false⟩

theorem unpaid_iff (l : Link) (o t) :
    (l.plea o t).failure=.yes ↔ l.due.through t=true ∧
      ∃ n, Received l.bond l.due l.receipts n ∧ n<l.bond.units :=
  Autonomy.Monthly.absent_iff ..



structure World where
  principal : Call.Trigger.Context
  performance : Key
  invalidity : Key
  acceptance : Key
  issueFee : Link
  others : List Link
  statements : List Plea := []

def opposite : Evidence → Evidence
  | .yes => .no
  | .no => .yes
  | e => e



def performed (g : Undertaking) (c : Call.Trigger.Context) (t : Moment) :=
  if Call.Trigger.scope g c then opposite (Call.Trigger.missing c t) else Evidence.unknown

theorem short_iff (g c t) :
    performed g c t=.no ↔ Call.Trigger.scope g c=true ∧ c.due.through t=true ∧
      c.complete=.yes ∧ Trace.Admissible (Call.Trigger.before c) ∧
      ∃ n, Received c.debt c.due (Call.Trigger.before c) n ∧ n<c.debt.units := by
  rw [← Call.Trigger.short]
  cases h : Call.Trigger.scope g c <;> cases e : Call.Trigger.missing c t <;>
    simp [performed,opposite,h,e]

def World.pleas (w : World) (g : Undertaking) (t : Moment) : List Plea :=
  let c := w.principal
  let d := c.debt.deal
  let linked := Call.Trigger.scope g c
  [⟨w.performance,.main,d,performed g c t,true⟩,
   ⟨w.invalidity,.main,d,if linked then opposite c.basis else .unknown,true⟩,
   ⟨w.acceptance,.main,d,if linked then c.noObjections else .unknown,true⟩,
   w.issueFee.plea .internal t] ++ w.others.map (fun a => a.plea .outside t) ++ w.statements



def World.linked (w : World) (g : Undertaking) :=
  let l := w.issueFee
  Call.Trigger.scope g w.principal && l.bond.debtor==g.parties.principal &&
    l.bond.creditor==g.parties.guarantor && l.bond.conduct==.doAct &&
    Trace.ordered l.receipts && w.others.all (fun a => a.bond.conduct==.doAct &&
      Trace.ordered a.receipts)

def World.audit (w : World) (g : Undertaking) (t : Moment) :=
  (w.linked g, closed (w.pleas g t), Dogma.balance w.principal.debt t w.principal.receipts,
    Dogma.balance w.issueFee.bond t w.issueFee.receipts,
    w.others.map (fun a => Dogma.balance a.bond t a.receipts))

theorem audit_iff (w : World) (g t a b ds) :
    w.audit g t=(true,true,a,b,ds) ↔
    w.linked g=true ∧ (∃ v, Consistent (w.pleas g t) v) ∧
    (∃ n, Received w.principal.debt t w.principal.receipts n ∧ Balances w.principal.debt.units n a) ∧
    (∃ n, Received w.issueFee.bond t w.issueFee.receipts n ∧ Balances w.issueFee.bond.units n b) ∧
    w.others.map (fun l => Dogma.balance l.bond t l.receipts)=ds := by
  simp only [World.audit,Prod.mk.injEq,Autonomy.Pleas.closed_iff,balance_iff]



structure Words where
  references : List Deal
  conditions : List Key
  marks : List Certificate.Attestation

def paper (x : Pause.Maturity.File) (u : Words) : Certificate.Paper :=
  let p := Reliance.copy x.copy
  ⟨{p.text with relatedAgreements:=u.references,requiredFacts:=u.conditions},p.earliest⟩

def verified (x : Pause.Maturity.File) (u : Words) :=
  Certificate.examine (paper x u) x.copy.sent.text.parties.guarantor u.marks .yes ==
    Certificate.Outcome.accepted

theorem verified_iff (x u) : verified x u=true ↔
    Certificate.Verified (paper x u) x.copy.sent.text.parties.guarantor u.marks .yes := by
  simp only [verified,beq_iff_eq,Certificate.verified_iff]

theorem reference_iff (x u p) :
    ((Autonomy.Pleas.asOne (paper x u) p).reference=true ↔ p.pact ∈ u.references) ∧
    (Autonomy.Pleas.mayUse .text (paper x u) p=true ↔ p.key ∈ u.conditions) := by
  exact ⟨by simp [Autonomy.Pleas.asOne,paper], (Autonomy.Pleas.written ..).1⟩



theorem apart (ks : List Key) (xs ys : List Plea)
    (h : ∀ p ∈ xs, p.key ∉ ks) (k) (m : k ∈ ks) (b) :
    observed (xs ++ ys) k b = observed ys k b := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have n : a.key≠k := fun e => h a (.head _) (e.symm ▸ m)
    have s := ih (fun p r => h p (.tail _ r))
    have z : (a.key != k) = true := (bne_iff_ne ..).mpr n
    simpa [observed,z] using s

end Dogma.Guarantee.ExternalThree
