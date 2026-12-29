import Dogma.PrincipalPactBooks



set_option autoImplicit false
namespace Dogma.Guarantee.Revision.Pact.Reservation
open Reserved

structure Issue where
  trail : Relay.File
  form : FormReading
  old : Nat
  events : List Key

def Issue.rules (x : Issue) := x.trail.copy.text.reservedPowers
def Issue.book (x : Issue) : Docket :=
  ⟨x.trail.d, x.trail.mode, x.rules, x.trail.certify⟩



def linked (x : Issue) (p : Initiative) :=
  let y := x.trail
  three y.d.text.parties && y.d.step.action == .handedOver &&
    y.copy == Reserved.paper x.book && y.inventory != .conflict &&
    (y.mode != .paper || y.signature == some y.d.text.parties.guarantor) &&
    Relay.legs y p.arrived

def Filed (x : Issue) (p : Initiative) (cut : Moment) : Prop :=
  let y := x.trail
  three y.d.text.parties = true ∧ y.d.step.action = .handedOver ∧
  y.copy = Reserved.paper x.book ∧ y.inventory ≠ .conflict ∧
  (y.mode ≠ .paper ∨ y.signature = some y.d.text.parties.guarantor) ∧
  Relay.legs y p.arrived = true ∧ certified x.book p x.old cut = true ∧
  p.arrived.through cut = true

theorem provenance {x p cut} (h : Filed x p cut) :
    p.edition = x.trail.copy ∧ p.issuer = x.trail.d.text.parties.guarantor ∧
    p.addressee = x.trail.d.text.parties.named ∧ Intake.Left x.trail.d p.arrived ∧
    x.trail.d.text.quantity = .fixed x.old ∧ cut.day ≤ x.trail.d.text.last ∧
    Certificate.Verified x.trail.copy p.issuer x.trail.certify x.trail.inventory := by
  obtain ⟨_,_,copy,inv,_,_,cert,_⟩ := h
  obtain ⟨d,g,b,left,n,last,seen⟩ := (certified_iff ..).mp cert
  have same := d.trans copy.symm
  obtain ⟨⟨_,vs⟩,_⟩ := (Certificate.nominal ..).mp seen
  rw [same] at vs
  exact ⟨same,g,b,left,n,last,inv,vs⟩

theorem viaPrincipal {x p cut} (h : Filed x p cut) (v : Relay.path x.trail = .viaPrincipal) :
    x.trail.d.step.recipient = x.trail.d.text.parties.principal ∧
    ∃ u, x.trail.onward = some u ∧ u.author = x.trail.d.text.parties.principal ∧
      u.recipient = x.trail.d.text.parties.named ∧ u.copy = p.edition ∧
      (Review.point x.trail.d.step.atTime).earlier u.atTime = true ∧
      u.atTime.earlier p.arrived = true := by
  rw [(provenance h).1]
  obtain ⟨_,_,_,_,_,legs,_⟩ := h
  have who : x.trail.d.step.recipient = x.trail.d.text.parties.principal := by
    unfold Relay.path at v
    split at v <;> simp_all
  cases u : x.trail.onward <;> simp [Relay.legs,v,u,who,and_assoc] at legs ⊢
  exact legs



theorem singleton (x : Issue) p cut (one : x.rules = [Relay.reserved])
    (cert : certified x.book p x.old cut = true) (past : p.arrived.through cut = true) :
    Filed x p cut ↔ Relay.delivered x.trail p.arrived = true := by
  have eq : Reserved.paper x.book = Relay.original x.trail.d x.trail.mode := by
    unfold Issue.book
    rw [one]
    rfl
  rw [Relay.delivered_iff]
  constructor
  · intro h
    obtain ⟨_,g,_,left,_,_,verify⟩ := provenance h
    obtain ⟨three,act,copy,_,sig,legs,_⟩ := h
    rw [g] at verify
    exact ⟨three,left,act,copy.trans eq,sig,verify,legs⟩
  · rintro ⟨three,_,act,copy,sig,verify,legs⟩
    exact ⟨three,act,copy.trans eq.symm,verify.1,sig,legs,cert,past⟩


def Fits (x : Issue) (p : Initiative) (r : Rule) : Prop :=
  covers x.old r.scope p.change = true ∧ shape x.form p r = true ∧
  ∀ k, r.condition = some k → k ∈ x.events

def allowed (x : Issue) (p : Initiative) (cs : List Answer) (cut : Moment) :=
  linked x p && check x.form x.book p x.old x.events cs cut

theorem allowed_iff (x p cs cut) :
    allowed x p cs cut = true ↔ Filed x p cut ∧
    ∃ r ∈ x.rules, Fits x p r ∧
      (r.withAssent = false ∨ ∃ a ∈ cs, valid p cut a = true) := by
  simp only [allowed,linked,check_iff,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,bne_iff_ne,Filed,Fits,and_assoc]
  rfl



def revoke (x : Issue) (p : Initiative) (cut : Moment) :=
  p.change == .cancel && allowed x p [] cut

theorem revoke_iff (x p cut) :
    revoke x p cut = true ↔ p.change = .cancel ∧ Filed x p cut ∧
    ∃ r ∈ x.rules, Fits x p r ∧ r.withAssent = false := by
  simp [revoke,allowed_iff]




def byAssent (x : Issue) (p : Initiative) (a : Answer) (cut : Moment) :=
  allowed x p [a] cut && !allowed x p [] cut

def Requires (x : Issue) (p : Initiative) : Prop :=
  (∃ r ∈ x.rules, Fits x p r) ∧
  ∀ r ∈ x.rules, Fits x p r → r.withAssent = true

theorem byAssent_iff (x p a cut) :
    byAssent x p a cut = true ↔
    Filed x p cut ∧ Requires x p ∧ valid p cut a = true := by
  simp only [byAssent,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    allowed_iff]
  constructor
  · rintro ⟨⟨f,r,m,b,y⟩,no⟩
    have all : ∀ u ∈ x.rules, Fits x p u → u.withAssent = true := by
      intro u k q
      cases h : u.withAssent
      · exact (no ⟨f,u,k,q,Or.inl (by simp [h])⟩).elim
      · rfl
    refine ⟨f,⟨⟨r,m,b⟩,all⟩,?_⟩
    simpa [all r m b] using y
  · rintro ⟨f,⟨⟨r,m,b⟩,all⟩,y⟩
    refine ⟨⟨f,r,m,b,Or.inr ⟨a,by simp,y⟩⟩,?_⟩
    rintro ⟨_,u,k,q,e|⟨_,g,_⟩⟩
    · simp [all u k q] at e
    · cases g




def Two (x : Issue) (r w : Rule) :=
  (x.rules = [r,w] ∨ x.rules = [w,r]) ∧
  r.scope = .changeAmount ∧ r.withAssent = true ∧
  w.scope = .revoke

theorem mixedAmount {x p r w n} (h : Two x r w) (m : p.change = .set n) (a cut) :
    byAssent x p a cut = true ↔ Filed x p cut ∧
    (shape x.form p r = true ∧ ∀ k, r.condition = some k → k ∈ x.events) ∧
    valid p cut a = true := by
  rw [byAssent_iff]
  rcases h with ⟨d|d,s,b,u⟩ <;> simp [Requires,d,Fits,s,m,u,b,covers]

theorem mixedRevoke {x p r w} (h : Two x r w) (m : p.change = .cancel) (cut) :
    revoke x p cut = true ↔ Filed x p cut ∧
    (shape x.form p w = true ∧ ∀ k, w.condition = some k → k ∈ x.events) ∧
    w.withAssent = false := by
  rw [revoke_iff]
  rcases h with ⟨d|d,s,_,u⟩ <;> simp [m,d,Fits,s,u,covers]

end Dogma.Guarantee.Revision.Pact.Reservation
