import Dogma.RenewalLinked
set_option autoImplicit false
namespace Dogma.Renewal.Security




def making (t : Moment) : Pact :=
  Trials.bothSign Trials.lease.first
    {Trials.lease.second with kind:=.labour,due:=t,b:={Trials.lease.second.b with object:=.work 9}}
def penalty (p : Pact) (agreed : Bool) : File :=
  ⟨linked p .penalty 2 81 10,agreed,[],.ordinary⟩

def missed (p : Pact) (c : Moment) (keep : Bool) :=
  effectAt .signatories .strict p c (penalty p keep)== .linked &&
  (p.effective.through p.second.due && p.second.due.earlier c)

theorem manufacturing (t c keep) :
    missed (making t) c keep=true ↔ Trials.cut.through c=true ∧
      keep=true ∧ Trials.cut.through t=true ∧ t.earlier c=true := by
  have h : tied (making t) (penalty (making t) keep)=true := by rfl
  have e : renew .strict (making t) c=Trials.cut.through c := by
    have x : agrees (making t) (making t).first.b.debtor (making t).fromDebtor=true :=
      (will ..).mpr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have y : agrees (making t) (making t).first.b.creditor (making t).fromCreditor=true :=
      (will ..).mpr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp only [renew,available,x,y]
    change (true && true && true && true && true && Trials.cut.through c && true &&
      true && true && true && !false && !false && true)=_
    simp
  unfold missed
  simp only [Bool.and_eq_true,beq_iff_eq,follows,Within,e]
  simp only [tied,Bool.and_eq_true,beq_iff_eq,Backing.attaches_iff] at h
  have q : (penalty (making t) keep).item.relation.method≠.independentGuarantee := by
    change Obligations.Security.Method.penalty≠.independentGuarantee;decide
  simp only [h.1,h.2,true_and]
  rw [and_iff_right q]
  change (((Trials.cut.through c=true ∧ Special.ordinary≠.openQuestion) ∧
      eligible .signatories (making t) (penalty (making t) keep)) ∧ Trials.cut.through t=true ∧ t.earlier c=true) ↔ _
  have k : eligible .signatories (making t) (penalty (making t) keep) ↔ keep=true := by
    simp [eligible,penalty,linked,making,Trials.lease,Trials.bothSign,Trials.old,Cession.Trials.claim]
  rw [k]; simp [and_assoc]

theorem afterBirth (p c k) (g : missed p c k=true) :
    p.effective.through p.second.due=true ∧ p.effective.earlier c=true := by
  simp only [missed,Bool.and_eq_true,Moment.through_iff,Moment.before_iff] at g ⊢
  omega

theorem dates :
    missed (making ⟨1,0⟩) Trials.cut true=false ∧
    missed (making ⟨1,0⟩) ⟨3,0⟩ true=false ∧
    missed (making Trials.cut) Trials.cut true=false ∧
    missed (making Trials.cut) ⟨2,2⟩ true=true ∧
    missed (making ⟨3,0⟩) ⟨3,1⟩ true=true ∧
    missed (making ⟨5,0⟩) ⟨3,1⟩ true=false ∧
    missed (making ⟨5,0⟩) ⟨5,0⟩ true=false ∧
    missed (making ⟨5,0⟩) ⟨5,1⟩ true=true ∧
    missed (making ⟨5,0⟩) ⟨5,1⟩ false=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Renewal.Security
