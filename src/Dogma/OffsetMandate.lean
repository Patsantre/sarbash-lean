import Dogma.OffsetContinuation
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Offset.Register.Audit.Mandate
open Actor Foreign

theorem instructions (a : Moment) (t : Tender) (x : Item Order) :
    x ∈ (atCut a t).frame.directions ↔ x ∈ t.frame.directions ∧ x.time.through a=true :=
  List.mem_filter

theorem cutTwice (a : Moment) (t : Tender) : atCut a (atCut a t)=atCut a t := by
  have idem (xs : List (Item Order)) :
      (xs.filter fun x => x.time.through a).filter (fun x => x.time.through a)=
      xs.filter fun x => x.time.through a := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases h : x.time.through a <;> simp [List.filter_cons,h,ih]
  simp only [atCut,idem]

theorem assignment (t : Tender) :
    (atCut t.frame.proposal.time t).frame.assigned=t.frame.assigned := by
  have once : opened (atCut t.frame.proposal.time t).frame = opened t.frame :=
    congrArg (fun q : Tender => q.frame.directions) (cutTwice t.frame.proposal.time t)
  unfold Actor.Frame.assigned Actor.Frame.intact
  rw [once]
  have keep :
      (atCut t.frame.proposal.time t).frame.directions.any (instructs t.frame.principal t.frame.proposal) =
      t.frame.directions.any (instructs t.frame.principal t.frame.proposal) := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true,instructions,instructions_iff]
    exact ⟨fun ⟨z,⟨m,_⟩,w⟩ => ⟨z,m,w⟩,fun ⟨z,m,w⟩ => ⟨z,⟨m,w.2.2.2.2.2.1⟩,w⟩⟩
  exact congrArg (fun b => t.frame.intact && b) keep

theorem asIssued (v d t) :
    support v d (atCut t.frame.proposal.time t)=support v d t := by
  have doc : documented d (atCut t.frame.proposal.time t)=documented d t := by
    let ids := fun u : Tender => d.notice.uid :: u.frame.proposal.uid ::
      u.frame.directions.map Item.uid
    change EventKeys.distinct (ids (atCut t.frame.proposal.time (atCut t.frame.proposal.time t)))=
      EventKeys.distinct (ids (atCut t.frame.proposal.time t))
    rw [cutTwice]
  have clean : (atCut t.frame.proposal.time t).frame.intact=t.frame.intact := by
    have once : opened (atCut t.frame.proposal.time t).frame = opened t.frame :=
      congrArg (fun q : Tender => q.frame.directions) (cutTwice t.frame.proposal.time t)
    unfold Actor.Frame.intact
    rw [once]
    rfl
  unfold support grounds
  rw [doc,assignment,clean]
  rfl

theorem noTwo (v d t) (a : Authorized v d t) :
    d.active.b.creditor ≠ d.passive.b.debtor := by
  obtain ⟨bond,giver,_,_,_,_,proper,_⟩ := a
  rw [←giver,←bond]
  exact proper.1.1

def Ground (v : Foreign.Reading) (d : Pair) (r : Route) : Prop :=
  d.active.b.debtor=d.passive.b.creditor ∧
  match r with
  | .ordinary => d.active.b.creditor=d.passive.b.debtor
  | .substitute t => ∃ u, d.delegated=some u ∧ Authorized v d u ∧
      t=atCut d.notice.time u ∧ Authorized v d t
  | .assignment .. => False

theorem identifiedRoute (v : Foreign.Reading) (f : Hearing.File) :
    Ground v f.d (expected f).route ↔ Direction v f.d := by
  have both : reciprocal f.d.active.b f.d.passive.b=true ↔
      f.d.active.b.debtor=f.d.passive.b.creditor ∧ f.d.active.b.creditor=f.d.passive.b.debtor :=
    by simp [reciprocal]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a,?_⟩
    split at h
    · exact Or.inl h
    · obtain ⟨u,mem,good,_⟩ := h
      exact Or.inr ⟨u,mem,good⟩
    · contradiction
  rintro ⟨a,h|⟨t,mem,good⟩⟩
  · simp [Ground,expected,(both.mpr ⟨a,h⟩),a,h]
  have notBoth : reciprocal f.d.active.b f.d.passive.b≠true :=
    fun q => noTwo _ _ _ good (both.mp q).2
  have cut : Authorized v f.d (atCut f.d.notice.time t) := by
    rw [←support_iff,←good.2.2.1,asIssued,support_iff]
    exact good
  refine ⟨a,?_⟩
  simp only [expected,if_neg notBoth,version,mem,dated]
  exact ⟨t,rfl,good,rfl,cut⟩

theorem usual (f : Hearing.File) (t : Option Tender)
    (ok : reciprocal f.d.active.b f.d.passive.b=true) :
    expected {f with d:={f.d with delegated:=t}}=expected f := by
  simp [expected,ok,version,matter]

theorem examination (k o f) :
    examine k o f=none ↔ ∃ u, o=some u ∧ dated (expected f).sent u=expected f := by
  cases o with
  | none => simp [examine]
  | some u =>
    simp only [examine,Option.some.injEq,exists_eq_left]
    generalize expected f=a
    obtain ⟨i,d,w,s,b,p⟩ := u
    obtain ⟨j,h,y,z,c,q⟩ := a
    cases b <;> simp [dated] <;>
      (repeat' split) <;> simp_all <;> intros <;> simp_all

theorem matched (r : Registry) (e : Event) (k who g)
    (type : e.what=.delivery k who) :
    attached (.grounded g) r e=none ↔
      ∃ c f u, r.copies k=some c ∧ r.acts c.act=some f ∧ g k=some u ∧
        dated (expected f).sent u=expected f := by
  cases s : r.copies k with
  | none => simp [attached,s,type]
  | some c =>
    cases h : r.acts c.act with
    | none => simp [attached,s,type,h]
    | some f => simp [attached,s,type,h,examination]
end Dogma.Offset.Register.Audit.Mandate
