import Dogma.OffsetRoleTrace
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Offset.Register.Audit.Dates.Roles.Sending



inductive Reading where | atEffect | atOffer
  deriving Repr, DecidableEq
inductive Reason where | futureDebt | premature
  deriving Repr, DecidableEq

def reason (w : Reading) (f : Hearing.File) : Option Reason :=
  if w=.atEffect ∨ reciprocal f.d.active.b f.d.passive.b=true then none
  else if !f.bornPassive.through f.d.notice.time then some .futureDebt
  else if ready f.d.passive f.d.notice.time then none else some .premature

def InTime (w : Reading) (f : Hearing.File) :=
  w=.atOffer → reciprocal f.d.active.b f.d.passive.b=false →
    f.bornPassive.through f.d.notice.time=true ∧
    (f.d.passive.permittedEarly=true ∨ Mature f.d.notice.time f.d.passive.term)

theorem reason_iff (w f) : reason w f=none ↔ InTime w f := by
  cases w <;> cases k : reciprocal f.d.active.b f.d.passive.b <;>
    cases z : f.bornPassive.through f.d.notice.time <;>
    simp [reason,InTime,k,z,ready,due_iff]
  cases f.d.passive.permittedEarly <;> simp

def block (w : Reading) (f : Hearing.File) :=
  {f with prohibited:=f.prohibited || (reason w f).isSome}

theorem open_iff (w f) : (block w f).prohibited=false ↔
    f.prohibited=false ∧ InTime w f := by
  rw [←reason_iff]
  cases h : reason w f <;> simp [block,h]

theorem samePapers (w f) :
    version (block w f)=version f ∧ Mandate.expected (block w f)=Mandate.expected f ∧
    (block w f).d=f.d ∧ (block w f).availableRight=f.availableRight := ⟨rfl,rfl,rfl,rfl⟩

def project (w : Reading) (r : Index) :=
  {r with acts:=fun k => (r.acts k).map (block w)}

def review (w g m r p v u es t) := Roles.review g m (project w r) p v u es t

theorem atEffect (g m r p v u es t) :
    review .atEffect g m r p v u es t=Roles.review g m r p v u es t := by
  have equality : project .atEffect r=r := by
    have q : (fun k => (r.acts k).map (block .atEffect))=r.acts := by
      funext k
      cases h : r.acts k with
      | none => rfl
      | some f => cases f <;> simp [block,reason]
    unfold project;rw [q]
  unfold review;rw [equality]

theorem timely (w g m r p v u es t out) (ok : review w g m r p v u es t=.ok out)
    (x z ds l i a b n) (mem : (x,some (z,ds)) ∈ out) (inside : l ∈ z.lines)
    (net : Line.action l=.net i a b n) :
    ∃ f, r.acts i=some f ∧ Sound g f ∧ f.prohibited=false ∧ InTime w f ∧
      Mandate.Ground p.law.view.parties f.d (Mandate.expected f).route ∧
      Veto.reject v (Ban.terms u f) f.d.notice.what x=false := by
  obtain ⟨_,_,_,_,_,h,_,_,_,_,_,_,act,_,_,sound,no,allow,posted,_⟩ :=
    Roles.trace g m (project w r) p v u es t out ok _ _ _ _ _ _ _ _ mem inside net
  simp only [project,Option.map_eq_some'] at act
  obtain ⟨f,get,rfl⟩ := act
  obtain ⟨clear,dates⟩ := (open_iff ..).mp no
  have k := (Mandate.authority _ _ _ _ _ _ _ _ _ _ posted).1
  exact ⟨f,get,sound,clear,dates,k,allow⟩
end Dogma.Offset.Register.Audit.Dates.Roles.Sending
