import Dogma.PactReservation




set_option autoImplicit false
namespace Dogma.Guarantee.Revision.Pact.Reservation
open Reserved

structure Subject where
  act : Initiative
  deal : Deal
  deriving DecidableEq

structure History (α : Type) where
  issue : Issue
  offer : Offer Subject α
  reply : Option Answer
  docs : Record Subject α

variable {α β : Type}

def History.act (x : History α) := x.offer.changed.act
def History.route (x : History α) := Relay.path x.issue.trail



def receipt (x : History α) (cut : Moment) : Option Moment := do
  let a ← x.reply
  if x.offer.source == x.issue.trail.d.text && x.act.change != Edit.cancel &&
      byAssent x.issue x.act a cut then some a.letter.received else none

def Effective (x : History α) (cut t : Moment) : Prop :=
  x.offer.source = x.issue.trail.d.text ∧ x.act.change ≠ .cancel ∧
  Filed x.issue x.act cut ∧ Requires x.issue x.act ∧
  ∃ a, x.reply = some a ∧ a.on = x.act ∧ a.accepts = true ∧
    a.letter.proposal = x.act.key ∧ a.letter.signer = x.act.addressee ∧
    a.letter.to = x.act.issuer ∧ x.act.arrived.earlier a.letter.sent = true ∧
    a.letter.sent.through a.letter.received = true ∧ a.letter.received.through cut = true ∧
    a.letter.received = t

theorem receipt_iff (x : History α) cut t :
    receipt x cut = some t ↔ Effective x cut t := by
  cases e : x.reply with
  | none => simp [receipt,Effective,e]
  | some a =>
    simp [receipt,Effective,e,byAssent_iff,Reserved.received,and_assoc]

theorem noChange (x : History α) cut :
    receipt x cut = none ↔ ¬ ∃ t, Effective x cut t := by
  simp only [← receipt_iff]
  cases receipt x cut <;> simp

theorem externalOnly (x : History α) (docs : Record Subject α) cut :
    receipt {x with docs := docs} cut = receipt x cut := rfl



def Inside (x : History α) (t cut : Moment) (v : Reach) (i : α) : Prop :=
  x.docs.inventory ≠ .conflict ∧
  ((Changed x.offer t cut x.docs ∧ i = x.offer.after) ∨
   (¬ Changed x.offer t cut x.docs ∧ x.docs.inventory = .complete ∧
     shield v x.route = true ∧ i = x.offer.before))

variable [DecidableEq α]

def resolve (x : History α) (cut : Moment) (v : Reach) :=
  (receipt x cut).map fun t =>
    (x.act.change,t,choose x.offer t cut v x.route x.docs)

theorem result_iff (x : History α) cut v e t i :
    resolve x cut v = some (e,t,some i) ↔
    Effective x cut t ∧ x.act.change = e ∧ Inside x t cut v i := by
  simp only [resolve,Option.map_eq_some',Prod.mk.injEq,receipt_iff,choose_iff,Inside]
  exact ⟨fun ⟨_,h,e,rfl,s⟩ => ⟨h,e,s⟩, fun ⟨h,e,s⟩ => ⟨_,h,e,rfl,s⟩⟩

theorem open_iff (x : History α) cut v e t :
    resolve x cut v = some (e,t,none) ↔
    Effective x cut t ∧ x.act.change = e ∧
      (x.docs.inventory = .conflict ∨
        (¬ Changed x.offer t cut x.docs ∧
          (x.docs.inventory ≠ .complete ∨ shield v x.route = false))) := by
  have u : choose x.offer t cut v x.route x.docs = none ↔
      x.docs.inventory = .conflict ∨
        (¬ Changed x.offer t cut x.docs ∧
          (x.docs.inventory ≠ .complete ∨ shield v x.route = false)) := by
    rw [← found_iff]
    unfold choose
    cases x.docs.inventory <;> cases x.docs.assent.any (yes x.offer t cut) <;>
      cases shield v x.route <;> simp
  rw [← u]
  simp only [resolve,Option.map_eq_some',Prod.mk.injEq,receipt_iff]
  exact ⟨fun ⟨_,h,e,rfl,s⟩ => ⟨h,e,s⟩, fun ⟨h,e,s⟩ => ⟨_,h,e,rfl,s⟩⟩

theorem preserved_iff (x : History α) cut v e t
    (full : x.docs.inventory = .complete) (cover : shield v x.route = true)
    (diff : x.offer.before ≠ x.offer.after) :
    resolve x cut v = some (e,t,some x.offer.before) ↔
    Effective x cut t ∧ x.act.change = e ∧ ¬ Changed x.offer t cut x.docs := by
  simp [result_iff,Inside,full,cover,diff]

theorem revised_iff (x : History α) cut v e t (diff : x.offer.before ≠ x.offer.after) :
    resolve x cut v = some (e,t,some x.offer.after) ↔
    Effective x cut t ∧ x.act.change = e ∧ x.docs.inventory ≠ .conflict ∧
      Changed x.offer t cut x.docs := by
  simp [result_iff,Inside,Ne.symm diff]



theorem necessary (x : History α) cut v e t i
    (yes : resolve x cut v = some (e,t,some i)) (diff : i ≠ x.offer.before) :
    i = x.offer.after ∧ x.offer.original ≠ x.offer.revision ∧
    ∃ s ∈ x.docs.assent, s.paper = x.offer ∧
      s.signer = x.issue.trail.d.text.parties.principal ∧
      s.addressee = x.issue.trail.d.text.parties.guarantor ∧
      t.earlier s.received = true ∧ s.received.through cut = true ∧
      s.accepts = true ∧ s.issuerAgrees = true := by
  obtain ⟨h,_,_,d⟩ := (result_iff ..).mp yes
  rcases d with ⟨⟨s,m,p,k,f,g,u,w,a,b⟩,eq⟩|⟨_,_,_,eq⟩
  · rw [h.1] at f g
    exact ⟨eq,k,s,m,p,f,g,u,w,a,b⟩
  exact (diff eq).elim


def Own (x : History α) (t cut : Moment) : Prop :=
  ∃ s ∈ x.docs.assent, s.paper = x.offer ∧
    s.signer = x.offer.source.parties.principal ∧
    s.addressee = x.offer.source.parties.guarantor ∧
    t.earlier s.received = true ∧ s.received.through cut = true ∧ s.accepts = true

theorem ownRequired (x : History α) t cut (h : Changed x.offer t cut x.docs) :
    Own x t cut := by
  obtain ⟨s,m,p,_,a,b,u,v,c,_⟩ := h
  exact ⟨s,m,p,a,b,u,v,c⟩

def observe (x : History α) (cut : Moment) (v : Reach) (read : α → β) :=
  (resolve x cut v).bind fun s => s.2.2.map read

theorem retained (x : History α) cut v t (read : α → β)
    (eff : Effective x cut t) (full : x.docs.inventory = .complete)
    (cover : shield v x.route = true) (no : ¬ Changed x.offer t cut x.docs) :
    observe x cut v read = some (read x.offer.before) := by
  unfold observe resolve
  rw [(receipt_iff ..).mpr eff]
  simp [unapproved _ _ _ _ _ _ full cover no]

theorem withoutOwn (x : History α) cut v t (read : α → β)
    (eff : Effective x cut t) (full : x.docs.inventory = .complete)
    (cover : shield v x.route = true) (no : ¬ Own x t cut) :
    observe x cut v read = some (read x.offer.before) :=
  retained x cut v t read eff full cover (mt (ownRequired x t cut) no)

theorem invariance (x y : History α) cut v t u (read : α → β)
    (hx : Effective x cut t) (hy : Effective y cut u)
    (fx : x.docs.inventory = .complete) (fy : y.docs.inventory = .complete)
    (cx : shield v x.route = true) (cy : shield v y.route = true)
    (nx : ¬ Changed x.offer t cut x.docs) (ny : ¬ Changed y.offer u cut y.docs)
    (same : x.offer.before = y.offer.before) :
    observe x cut v read = observe y cut v read := by
  rw [retained _ _ _ _ _ hx fx cx nx,retained _ _ _ _ _ hy fy cy ny,same]

end Dogma.Guarantee.Revision.Pact.Reservation
