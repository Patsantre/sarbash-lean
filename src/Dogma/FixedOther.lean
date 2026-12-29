import Dogma.FixedOffer
import Dogma.AgencyForeign

set_option autoImplicit false
namespace Dogma.Timing.Fixed.Other
open Agency.Other (duty mapped)
open DefaultTime




structure Route where
  raw : Record
  term : Term
  offer : Foreign.Tender
  person : Recipient.File
  deriving Repr,DecidableEq

structure ReplyAct where
  request : Item Delivery
  speaker : Person
  answer : Reply
  canRefuse : Bool
  deriving Repr,DecidableEq



def link (q : Route) :=
  q.raw.proposal==q.offer.frame.proposal && rest q.raw==q.offer.frame.principal &&
  q.offer.due.day==(window q.term.span).last && q.raw.proposal.time.through q.offer.due &&
  q.person.transfers.isEmpty &&
  (Actor.opened q.offer.frame).all (fun h =>
    (file q.raw).paid.all (fun e => e.uid != h.uid && e.time != h.time))

def Joint (q : Route) :=
  q.raw.proposal=q.offer.frame.proposal ∧ rest q.raw=q.offer.frame.principal ∧
  q.offer.due.day=(window q.term.span).last ∧ q.raw.proposal.time.through q.offer.due=true ∧
  q.person.transfers=[] ∧
  ∀ h ∈ Actor.opened q.offer.frame, ∀ e ∈ (file q.raw).paid, e.uid≠h.uid ∧ e.time≠h.time

theorem link_iff (q) : link q=true ↔ Joint q := by
  have h : q.person.transfers.isEmpty=true ↔ q.person.transfers=[] := by
    cases q.person.transfers <;> simp [List.isEmpty]
  simp [link,Joint,List.all_eq_true,h,and_assoc]

def permits (q : Route) (a : ReplyAct) :=
  a.request==q.raw.proposal && a.speaker==q.raw.proposal.what.recipient &&
    (a.answer != .refused || a.speaker==q.raw.claim.creditor || a.canRefuse)

def Answers (q : Route) (a : ReplyAct) :=
  a.request=q.raw.proposal ∧ a.speaker=q.raw.proposal.what.recipient ∧
    (a.answer≠.refused ∨ a.speaker=q.raw.claim.creditor ∨ a.canRefuse=true)

theorem replies (q a) : permits q a=true ↔ Answers q a := by
  simp [permits,Answers,or_assoc,and_assoc]

def projected (q : Route) :=
  {q.raw with proposal:=(mapped q.offer).frame.asDebtor}

def valid (v : Foreign.Reading) (q : Route) (a : ReplyAct) :=
  link q && duty q.person v q.offer==some true && permits q a

def Suitable (v : Foreign.Reading) (q : Route) (a : ReplyAct) :=
    Joint q ∧ Agency.Other.Linked q.person q.offer ∧ Foreign.Proper (mapped q.offer) ∧
    (∃ p, Foreign.Cause v q.offer p) ∧ Answers q a

theorem valid_iff (v q a) : valid v q a=true ↔ Suitable v q a := by
  simp [valid,Suitable,link_iff,Agency.Other.required,replies,and_assoc]

theorem projection {q} (h : Joint q) :
    (projected q).proposal.uid=q.raw.proposal.uid ∧
    (projected q).proposal.deal=q.raw.proposal.deal ∧
    (projected q).proposal.time=q.raw.proposal.time ∧
    (projected q).proposal.what.forKey=q.raw.proposal.what.forKey ∧
    (projected q).proposal.what.object=q.raw.proposal.what.object ∧
    (projected q).proposal.what.units=q.raw.proposal.what.units ∧
    (projected q).proposal.what.giver=q.raw.claim.debtor ∧
    (projected q).proposal.what.recipient=q.raw.claim.creditor ∧
    rest (projected q)=rest q.raw := by
  rcases h with ⟨j,k,_⟩
  have w : (projected q).proposal.time=q.raw.proposal.time := by rw [j]; rfl
  simp only [j]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have g := congrArg Bond.debtor k.symm; exact g
  · have g := congrArg Bond.creditor k.symm; exact g
  · have h' : file (projected q)=file q.raw := by
      unfold file
      rw [w]
      rfl
    rw [rest,h',w];rfl

theorem notOverdue {v q a} (h : Suitable v q a) :
    ¬ Foreign.Cause v q.offer .overdue := by
  intro x
  have p := h.1.2.2.2.1
  rw [h.1.1] at p
  have n := x.2.2.1
  simp only [Moment.before_iff,Moment.through_iff] at p n
  omega

structure Result where
  actual : Item Delivery
  ground : Foreign.Reason
  got : Bool
  creditorLate : Bool
  unpaidToCreditor : Nat
  deriving Repr,DecidableEq

def inspect (v : Foreign.Reading) (q : Route) (a : ReplyAct) : List Result :=
  if valid v q a then
    match answer (projected q) q.term a.answer with
    | none => []
    | some (u,d) => (Foreign.grounds v q.offer).map fun c =>
      ⟨q.raw.proposal,c,u,d,if u then 0 else (rest q.raw).units⟩
  else []

def Entitled (v : Foreign.Reading) (q : Route) (a : ReplyAct) (z : Result) :=
  Suitable v q a ∧ within (projected q) q.term=true ∧
  Foreign.Cause v q.offer z.ground ∧ z.actual=q.raw.proposal ∧
  z.got=(a.answer==Reply.received) ∧ z.creditorLate=(a.answer==Reply.refused) ∧
  z.unpaidToCreditor=(if a.answer=.received then 0 else (rest q.raw).units)

theorem exact (v q a z) : z ∈ inspect v q a ↔ Entitled v q a z := by
  have h {v q a} (_ : Suitable v q a) (p : within (projected q) q.term=true) :
      answer (projected q) q.term a.answer =
      some (a.answer==Reply.received,a.answer==Reply.refused) :=
    (outcome ..).mpr ⟨p,rfl,rfl⟩
  cases w : valid v q a
  · simp [inspect,w,Entitled,←valid_iff]
  have b := (valid_iff ..).mp w
  cases e : within (projected q) q.term
  · simp [inspect,w,answer,e,Entitled]
  · cases z with
    | mk x c got late n =>
      rw [inspect,if_pos w,h b e,List.mem_map]
      simp only [Entitled,Result.mk.injEq,b,e,true_and,Foreign.grounds_iff]
      constructor
      · rintro ⟨p,g,rfl,rfl,rfl,rfl,rfl⟩; exact ⟨g,rfl,rfl,rfl,by simp⟩
      · rintro ⟨g,rfl,rfl,rfl,rfl⟩; exact ⟨c,g,rfl,rfl,rfl,rfl,by simp⟩

theorem refusal {v q a z} (h : z ∈ inspect v q a) :
    z.creditorLate=true ↔ DefaultTime.Mora (atReply (projected q) q.term a.answer) := by
  have w := (exact ..).mp h
  rw [w.2.2.2.2.2.1,beq_iff_eq,← creditor_iff,mora _ _ _ w.2.1]

theorem onReceipt {v q a z} (h : z ∈ inspect v q a) (k : z.got=true)
    (w : Recipient.Reading) :
    z.unpaidToCreditor=0 ∧
    Recipient.routed w q.person q.offer.frame.asDebtor [] q.raw.proposal.time =
      some (settle (rest q.raw).units (rest q.raw).units) := by
  obtain ⟨l,m,_,_,g,_,p⟩ := (exact ..).mp h
  have b : a.answer=.received := (beq_iff_eq ..).mp (g.symm.trans k)
  have proper := l.2.2.1
  have d := (Foreign.receipt_iff _ z.got).mpr ⟨proper.1,proper.2.1,k⟩
  have credit := (Agency.Other.credited w _ _ _ q.raw.proposal.time l.2.1 d).2.2
  obtain ⟨_,_,_,_,_,_,_,_,n,_⟩ := (basis ..).mp m
  have eq := projection l.1
  have units : q.offer.frame.proposal.what.units=(rest q.raw).units := by
    rw [← l.1.1,← eq.2.2.2.2.2.1,n,eq.2.2.2.2.2.2.2.2]
  have moment : q.offer.frame.proposal.time.through q.raw.proposal.time=true := by
    rw [l.1.1]; simp [Moment.through]
  rw [moment,if_pos rfl,units,← l.1.2.1] at credit
  exact ⟨p.trans (if_pos b),credit⟩

theorem exists_iff (v q a) :
    (∃ z, z ∈ inspect v q a) ↔ Suitable v q a ∧ within (projected q) q.term=true := by
  constructor
  · rintro ⟨z,h⟩; have e := (exact ..).mp h; exact ⟨e.1,e.2.1⟩
  · rintro ⟨h,w⟩
    obtain ⟨c,j⟩ := h.2.2.2.1
    refine ⟨⟨q.raw.proposal,c,_,_,_⟩,(exact ..).mpr ⟨h,w,j,rfl,rfl,rfl,rfl⟩⟩

end Dogma.Timing.Fixed.Other
