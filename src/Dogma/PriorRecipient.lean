import Dogma.FixedOther
import Dogma.AgencyPrior




set_option autoImplicit false
namespace Dogma.Timing.Fixed.Other.Prior
open Agency (asCreditor)
open Agency.History (delivered closed total)
open DefaultTime

def original (q : Route) := {q.person with bond:=q.raw.claim}
def prior (q : Route) := (file q.raw).paid
def adjusted (q : Route) :=
  {q.raw with history:=delivered (original q) q.raw.history}

theorem prior_iff (q e) :
    e ∈ prior q ↔ e ∈ q.raw.history ∧ e.time.through q.raw.proposal.time=true := by
  simp [prior,file,List.mem_filter]

theorem same (q : Route) :
    (file (adjusted q)).paid=delivered (original q) (prior q) := by
  simp only [file,adjusted,delivered,prior]
  induction q.raw.history with
  | nil => rfl
  | cons a xs ih =>
    cases e : a.time.through q.raw.proposal.time <;>
      simp [List.filter_cons,Agency.asCreditor,e,Agency.asCreditor] at ih ⊢ <;> exact ih

theorem rest_iff {w q} (h : closed w (original q) (prior q)=true) :
    rest (adjusted q)={q.raw.claim with
      units:=q.raw.claim.units - total q.raw.proposal.time (prior q)} := by
  have p := (Agency.History.credited w _ _ q.raw.proposal.time h).1
  unfold rest DefaultTime.remaining
  rw [same]
  change {q.raw.claim with units:=q.raw.claim.units - volume (original q).bond q.raw.proposal.time (delivered (original q) (prior q))}=_
  rw [p]

def linked (q : Route) :=
  q.person.bond == q.offer.frame.principal &&
    (q.offer.frame.principal == rest q.raw || q.offer.frame.principal == rest (adjusted q))

def allowed (w : Recipient.Reading) (q : Route) :=
  linked q && closed w (original q) (prior q)

def PriorOK (w : Recipient.Reading) (q : Route) :=
  q.person.bond=q.offer.frame.principal ∧
    (q.offer.frame.principal=rest q.raw ∨ q.offer.frame.principal=rest (adjusted q)) ∧
    Trace.Admissible (prior q) ∧ ∀ e ∈ prior q, e.what.giver≠e.what.recipient ∧
      Qualifies q.raw.claim (asCreditor q.raw.claim e) ∧ Recipient.Protected w (original q) e

theorem allowed_iff (w q) : allowed w q=true ↔ PriorOK w q := by
  simp only [allowed,linked,PriorOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Agency.History.each,and_assoc]
  rfl

def prepare (q : Route) : Route :=
  let d := adjusted q
  let b := rest d
  {q with raw:=d,person:={q.person with bond:=b},offer:={q.offer with frame:={q.offer.frame with principal:=b}}}

def decideAt (w : Recipient.Reading) (v : Foreign.Reading) (q : Route) (a : ReplyAct) :=
  if allowed w q then Other.inspect v (prepare q) a else []

def Entitlement (w v q a z) :=
  PriorOK w q ∧ Other.Entitled v (prepare q) a z

theorem exact (w v q a z) : z ∈ decideAt w v q a ↔ Entitlement w v q a z := by
  cases h : allowed w q <;> simp [decideAt,Entitlement,←allowed_iff,h,Other.exact]

theorem payable {w v q a z} (h : z ∈ decideAt w v q a) :
    z.actual=q.raw.proposal ∧
    z.actual.what.units=q.raw.claim.units-total q.raw.proposal.time (prior q) ∧
    z.unpaidToCreditor=(if a.answer=.received then 0 else z.actual.what.units) := by
  obtain ⟨p,e⟩ := (exact ..).mp h
  have d := ((Bool.and_eq_true ..).mp ((allowed_iff ..).mpr p)).2
  have b := projection e.1.1
  obtain ⟨_,_,_,_,_,_,_,_,n,_⟩ := (basis ..).mp e.2.1
  rw [b.2.2.2.2.2.2.2.2,b.2.2.2.2.2.1] at n
  have claim : z.actual=q.raw.proposal := e.2.2.2.1
  change q.raw.proposal.what.units=(rest (adjusted q)).units at n
  refine ⟨claim,?_,?_⟩
  · rw [claim,n,rest_iff d]
  · rw [e.2.2.2.2.2.2,claim,n]
    rfl

theorem credit {w v q a z} (h : z ∈ decideAt w v q a) {e} (m : e ∈ prior q) :
    Recipient.routed w (original q) e [] q.raw.proposal.time=
      some (settle q.raw.claim.units e.what.units) := by
  have p := ((Bool.and_eq_true ..).mp ((allowed_iff ..).mpr ((exact ..).mp h).1)).2
  have u := (Agency.History.credited _ _ _ q.raw.proposal.time p).2 e m
  rw [if_pos ((prior_iff ..).mp m).2] at u
  exact u

theorem refusal {w v q a z} (h : z ∈ decideAt w v q a) :
    z.creditorLate=true ↔ DefaultTime.Mora
      (atReply (projected (prepare q)) q.term a.answer) :=
  Other.refusal ((Other.exact ..).mpr ((exact ..).mp h).2)

theorem receipt {w v q a z} (h : z ∈ decideAt w v q a) (k : z.got=true) :
    z.unpaidToCreditor=0 ∧
    Recipient.routed w (prepare q).person (prepare q).offer.frame.asDebtor []
      q.raw.proposal.time=some (settle (rest (adjusted q)).units (rest (adjusted q)).units) :=
  Other.onReceipt ((Other.exact ..).mpr ((exact ..).mp h).2) k w

end Dogma.Timing.Fixed.Other.Prior
