import Dogma.ThirdFormation
import Dogma.ThirdWays
import Dogma.Distinct




set_option autoImplicit false
namespace Dogma.Third.Worker

def common430 (c : Arrangement) (x : Item Grant) (t : Moment) (p d : Person) :=
  c.left != c.right && x.time.through t && x.what.basis == .agreement &&
    towards c [x] p d

theorem access_iff (c x t p d) :
    common430 c x t p d=true ↔ c.left≠c.right ∧ x.time.through t=true ∧
    x.what.basis=.agreement ∧ p≠c.left ∧ p≠c.right ∧ Designated c p d x := by
  simp [common430,grant_iff,and_assoc]

theorem kindIrrelevant (c x t p d k) :
    common430 {c with kind:=k} x t p d=common430 c x t p d := rfl

structure Policy where
  insurerContract : Arrangement
  protectedPerson : Person
  life : Bool
  health : Bool
  condition : Item Grant
  deriving Repr, DecidableEq

structure Job where
  employer : Person
  worker : Person
  startAt : Moment
  untilAt : Moment
  deriving Repr, DecidableEq

structure Papers where
  terms : Policy
  archive : List Policy
  votes : List Origin.Consent
  job : Job
  deriving Repr, DecidableEq

def meeting (f : Papers) : Origin.Assembly :=
  let c := f.terms.insurerContract
  ⟨c.left,c.right,[],f.terms.condition.uid,f.votes⟩

def signed (f : Papers) :=
  let a := meeting f
  (f.archive.filter fun r => r.condition.uid == a.draft)==[f.terms] &&
    Origin.concord a && Many.distinct (f.votes.map Origin.Consent.actor) &&
    f.votes.all (fun v => decide (v.actor ∈ a.people))

def matchesJob (f : Papers) (p : Person) :=
  let a := f.terms
  a.life && a.health && p==a.protectedPerson && p==f.job.worker &&
    a.insurerContract.left==f.job.employer &&
    f.job.startAt.through a.condition.time && a.condition.time.earlier f.job.untilAt

def illustration (f : Papers) (t : Moment) (p : Person) :=
  let c := f.terms.insurerContract
  signed f && matchesJob f p && common430 c f.terms.condition t p c.right

theorem worker_iff (f t p) :
    illustration f t p=true ↔ signed f=true ∧
    f.terms.life=true ∧ f.terms.health=true ∧ p=f.terms.protectedPerson ∧
    p=f.job.worker ∧ f.terms.insurerContract.left=f.job.employer ∧
    f.job.startAt.through f.terms.condition.time=true ∧
    f.terms.condition.time.earlier f.job.untilAt=true ∧
    common430 f.terms.insurerContract f.terms.condition t p f.terms.insurerContract.right=true := by
  simp [illustration,matchesJob,and_assoc]

theorem nonSigner {f t p} (h : illustration f t p=true) :
    Origin.Agreed (meeting f) ∧ (∀ v ∈ f.votes, v.actor ≠ p) ∧
    towards f.terms.insurerContract [f.terms.condition] p f.terms.insurerContract.right=true := by
  simp only [illustration,Bool.and_eq_true,signed,Origin.concord_iff,List.all_eq_true,
    decide_eq_true_eq,common430] at h
  obtain ⟨⟨⟨⟨⟨_,m⟩,_⟩,a⟩,_⟩,_,b⟩ := h
  obtain ⟨l,r,_⟩ := (grant_iff ..).mp b
  refine ⟨m,?_,b⟩
  intro v hv eq
  have e := a v hv
  simp [eq,meeting,Origin.Assembly.people,l,r] at e

end Dogma.Third.Worker
