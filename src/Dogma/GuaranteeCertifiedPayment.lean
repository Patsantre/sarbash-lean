import Dogma.GuaranteeCertificate


set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace Dogma.Guarantee.Certificate
open Assignee Review

def fromEdition (d : Assignee.Edition) : Paper :=
  ⟨Intake.original d.document,d.document.since⟩

def settle (d : Paper) (xs : List Attestation) (v : Evidence) (c : Assignee.File)
    (x : Inquiry) (f : Call.Request) (e : Item Ledger.Payment) (t : Moment) :=
  if (c.provided.map fromEdition == some d) &&
      examine d c.issued.parties.guarantor xs v == .accepted then
    Assignee.settle c x f e t
  else none

theorem steps (d xs v c x f e t p z) : settle d xs v c x f e t=some (p,z) ↔
    (∃ a, c.provided=some a ∧ fromEdition a=d) ∧
    Verified d c.issued.parties.guarantor xs v ∧ Assignee.settle c x f e t=some (p,z) := by
  rw [←Option.map_eq_some',←verified_iff]
  unfold settle
  simp only [Bool.and_eq_true,beq_iff_eq]
  split
  · rename_i h;rw [and_iff_right h.1,and_iff_right h.2]
  · rename_i h
    constructor
    · intro y; cases y
    · intro y;exact False.elim (h ⟨y.1,y.2.1⟩)

theorem payment_iff (d xs v c x f e t p z) :
    settle d xs v c x f e t=some (p,z) ↔
    (∃ a, c.provided=some a ∧ fromEdition a=d) ∧
    Verified d c.issued.parties.guarantor xs v ∧
    x.base=c.issued ∧ continuing c f e=true ∧ authentic c x f e=true ∧
    beneficiary c e=p ∧ Unified.fullFile (current c x e) f=true ∧
    Unified.Conditions (current c x e) f e t ∧
    z=(x.payable-e.what.units,f.requested-e.what.units,e.what.units) := by
  rw [steps,settled_iff]

theorem sameFile {d xs v c x f e t p z} (h : settle d xs v c x f e t=some (p,z)) :
    d.text.issueDate=some c.issued.issued.day ∧
    d.text.guarantor=some e.what.guarantor ∧ d.text.beneficiary=some c.issued.parties.named ∧
    d.text.principal=some c.issued.parties.principal ∧ d.text.secured=some c.issued.secured ∧
    d.text.callEvent=some c.issued.trigger ∧ d.text.assignment=c.clause ∧
    d.text.presentation=x.terms ∧ d.earliest=x.since ∧
    e.what.received=true ∧ e.what.beneficiary=p ∧ f.main.fromParty=p ∧
    ∃ a ∈ xs, a.paper=d ∧ a.author=e.what.guarantor ∧ a.effective=true ∧
      ∀ g b, a.rule=.pact g b → g=e.what.guarantor ∧ b=c.issued.parties.named := by
  obtain ⟨⟨u,r,rfl⟩,k,b⟩ := (steps ..).mp h
  obtain ⟨a,l,cl,dt,form,policy,_⟩ := provenEdition _ _ _ _ _ _ _ b
  have same := Option.some.inj (l.symm.trans r)
  subst a
  have eq := form.trans ((settled_iff ..).mp b).1
  obtain ⟨sender,payee,got,_,_,issuer,_⟩ := rightParty _ _ _ _ _ _ _ b
  obtain ⟨_,_,_,_,_,w,m,n,o,y,g⟩ := k
  have named : (fromEdition u).text.beneficiary=some c.issued.parties.named :=
    congrArg (fun h : Undertaking => some h.parties.named) eq
  refine ⟨congrArg (fun h : Undertaking => some h.issued.day) eq,?_,named,
    congrArg (fun h : Undertaking => some h.parties.principal) eq,congrArg (fun h : Undertaking => some h.secured) eq,
    congrArg (fun h : Undertaking => some h.trigger) eq,cl,policy,dt,got,payee,sender,
    w,m,n,o.trans issuer.symm,y,?_⟩
  · rw [issuer];exact congrArg (fun h : Undertaking => some h.parties.guarantor) eq
  intro i j a
  obtain ⟨ng,nb⟩ := g i j a
  exact ⟨ng.trans issuer.symm,Option.some.inj (nb.symm.trans named)⟩

theorem oneDocument {d d' xs ys v w c x f e t p z x' f' e' t' p' z'}
    (a : settle d xs v c x f e t=some (p,z))
    (b : settle d' ys w c x' f' e' t'=some (p',z')) : d=d' := by
  have l := Option.map_eq_some'.mpr ((steps ..).mp a).1
  have r := Option.map_eq_some'.mpr ((steps ..).mp b).1
  exact Option.some.inj (l.symm.trans r)

end Dogma.Guarantee.Certificate
