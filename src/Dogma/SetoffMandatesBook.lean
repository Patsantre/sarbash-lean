import Dogma.SetoffMandates





set_option autoImplicit false
namespace Dogma.Offset.Mandates
open Delegated Delegated.Terms Delegated.Terms.Prospect.Draft.Apart
open Foreign (Tender)

inductive Window where
  | offerSend
  | sendReceipt
  deriving DecidableEq, Repr

def Window.start (w : Window) (t : Tender) (s : Moment) :=
  match w with
  | .offerSend => t.frame.proposal.time
  | .sendReceipt => s

def Window.finish (w : Window) (s k : Moment) :=
  match w with
  | .offerSend => s
  | .sendReceipt => k



def initial (a : Acts) (b : Book) (t : Tender) :=
  let h := t.frame.proposal.time
  h.through b.claims.notice.time && b.paid.all (fun p => p.time.earlier h) &&
    t.frame.intact && Foreign.usable t && t.frame.directions.any (alive a t h)

def Initial (a : Acts) (b : Book) (t : Tender) :=
  let h := t.frame.proposal.time
  h.through b.claims.notice.time=true ∧ (∀ p ∈ b.paid, p.time.earlier h=true) ∧
    t.frame.intact=true ∧ Foreign.Proper t ∧ Has a t h

theorem initial_iff (a b t) : initial a b t=true ↔ Initial a b t := by
  simp only [initial,Initial,Has,Bool.and_eq_true,List.all_eq_true,Foreign.usable_iff,
    List.any_eq_true,alive_iff,and_assoc]

def gate (w : Window) (a : Acts) (m : Mode) (b : Book) :=
  b.claims.delegated.any fun t => b.claims.notice.what.received.any fun k =>
    let s := b.claims.notice.time
    let r := w.finish s k
    initial a b t && coherent a (Actor.opened (atSend r t).frame) &&
      test a t (w.start t s) r m

def Validity (w : Window) (a : Acts) (m : Mode) (b : Book) :=
  ∃ t k, b.claims.delegated=some t ∧ b.claims.notice.what.received=some k ∧
    Initial a b t ∧ Coherent a (Actor.opened (atSend (w.finish b.claims.notice.time k) t).frame) ∧
    Allows a t (w.start t b.claims.notice.time) (w.finish b.claims.notice.time k) m

theorem gate_iff (w a m b) : gate w a m b=true ↔ Validity w a m b := by
  cases e : b.claims.delegated <;> cases f : b.claims.notice.what.received <;>
    simp [gate,Validity,e,f,Option.any,initial_iff,coherent_iff,test_iff,and_assoc]

def records (w : Window) (a : Acts) (m : Mode) (v : Reading) (s : Size) (b : Book) (cut : Moment) :=
  (report v (trial b) .sent s cut).filter fun z =>
    z.role == .order && gate w a m b &&
      (w == .offerSend || decide (z ∈ report v (trial b) .served s cut))



def Result (w : Window) (a : Acts) (m : Mode) (v : Reading) (s : Size)
    (b : Book) (cut : Moment) (z : Answer) :=
  Finding v (trial b) .sent s cut z ∧ z.role=.order ∧ Validity w a m b ∧
    (w=.sendReceipt → Finding v (trial b) .served s cut z)

theorem records_iff (w a m v s b cut z) :
    z ∈ records w a m v s b cut ↔ Result w a m v s b cut z := by
  cases w <;> simp [records,Result,List.mem_filter,gate_iff,reported,and_assoc]

theorem original (v : Reading) (b : Book) (t : Tender) :
    Initial {} b t ∧ Allows {} t t.frame.proposal.time b.claims.notice.time .strict ↔
    Lane.Stable v b.paid b.claims.notice.time b.claims.passive.term t .order := by
  have has : Has {} t t.frame.proposal.time ↔
      ∃ e ∈ t.frame.directions, Actor.Instruction t.frame.principal t.frame.proposal e := by
    simp only [Has,plain]
    rfl
  constructor
  · rintro ⟨⟨d,p,i,g,u⟩,_,k⟩
    have fixed : Lane.Unchanged b.claims.notice.time t := (lane_iff ..).mp k
    exact ⟨d,p,(Lane.unchanged _ _ d).mp fixed,i,g,⟨i,has.mp u⟩,by simp⟩
  · rintro ⟨d,p,f,i,g,c,_⟩
    have comm : Actor.Commissioned t.frame := c
    have u := has.mpr comm.2
    exact ⟨⟨d,p,i,g,u⟩,u,(lane_iff ..).mpr ((Lane.unchanged _ _ d).mpr f)⟩



theorem legacy_iff (v s b cut z) :
    z ∈ records .offerSend {} .strict v s b cut ↔
      z ∈ Lane.records v s b cut ∧ z.role=.order := by
  rw [records_iff,Lane.records_iff]
  constructor
  · rintro ⟨h,o,⟨t,_,e,_,u,_,g⟩,_⟩
    refine ⟨⟨h,t,e,?_⟩,o⟩
    rw [o]
    exact (original v b t).mp ⟨u,g⟩
  · rintro ⟨⟨h,t,e,g⟩,o⟩
    rw [o] at g
    obtain ⟨u,q⟩ := (original v b t).mpr g
    refine ⟨h, o, ?_, by simp⟩
    obtain ⟨_,k,_,_,j,_⟩ := h
    refine ⟨t,k,e,j,u,?_,q⟩
    exact fun _ _ _ _ ne eq => False.elim (ne eq)

theorem widen {w a m n v s b cut z} (h : z ∈ records w a m v s b cut)
    (imp : ∀ t l r, Allows a t l r m → Allows a t l r n) :
    z ∈ records w a n v s b cut := by
  obtain ⟨f,o,⟨t,k,i,j,u,c,g⟩,q⟩ := (records_iff ..).mp h
  exact (records_iff ..).mpr ⟨f,o,⟨t,k,i,j,u,c,imp _ _ _ g⟩,q⟩

theorem hierarchy (w a v s b cut z) :
    (z ∈ records w a .strict v s b cut → z ∈ records w a .same v s b cut) ∧
    (z ∈ records w a .same v s b cut → z ∈ records w a .enough v s b cut) :=
  ⟨fun h => widen h (fun _ _ _ => strict_same),fun h => widen h (fun _ _ _ => same_enough)⟩



theorem criterion {a v s b cut z t k}
    (sent : Finding v (trial b) .sent s cut z)
    (served : Finding v (trial b) .served s cut z)
    (role : z.role=.order) (spec : b.claims.delegated=some t)
    (seen : b.claims.notice.what.received=some k) (early : Initial a b t)
    (aliases : Coherent a (Actor.opened (atSend k t).frame)) (m) :
    z ∈ records .sendReceipt a m v s b cut ↔ Allows a t b.claims.notice.time k m := by
  rw [records_iff]
  constructor
  · rintro ⟨_,_,⟨t',k',i,j,_,_,g⟩,_⟩
    cases Option.some.inj (i.symm.trans spec)
    cases Option.some.inj (j.symm.trans seen)
    exact g
  · intro g
    exact ⟨sent,role,⟨t,k,spec,seen,early,aliases,g⟩,fun _ => served⟩

theorem inOrder {v s b cut z k}
    (sent : Finding v (trial b) .sent s cut z)
    (seen : b.claims.notice.what.received=some k) :
    b.claims.notice.time.through k=true := by
  obtain ⟨_,_,_,_,_,_,p,_⟩ := sent
  obtain ⟨_,_,_,_,_,j,_,d,_⟩ := p
  cases Option.some.inj (j.symm.trans seen)
  exact d




theorem renewal {v s b cut z t k}
    (sent : Finding v (trial b) .sent s cut z)
    (served : Finding v (trial b) .served s cut z)
    (role : z.role=.order) (spec : b.claims.delegated=some t)
    (seen : b.claims.notice.what.received=some k) (early : Initial {} b t) :
    z ∈ records .sendReceipt {} .same v s b cut ∧
    z ∈ records .sendReceipt {} .enough v s b cut ∧
    (z ∈ records .sendReceipt {} .strict v s b cut ↔
      ∀ e ∈ t.frame.directions, Live {} t k e → e.time.through b.claims.notice.time=true) := by
  have date := inOrder sent seen
  have first := ((withoutRevocation t _ _ early.1).2.mpr early.2.2.2.2).2
  have c := criterion sent served role spec seen early (fun _ _ _ _ ne eq => False.elim (ne eq))
  rw [c,c,c,strict_iff _ _ _ _ date]
  have j := (withoutRevocation t _ k date).1.mpr first
  refine ⟨j,same_enough j,fun u => u.2.2,fun h => ⟨first,?_,h⟩⟩
  simp [Lasts]




theorem replacement_iff {a v s b cut z t k}
    (ok : z ∈ records .sendReceipt a .enough v s b cut)
    (spec : b.claims.delegated=some t) (seen : b.claims.notice.what.received=some k) :
    z ∉ records .sendReceipt a .same v s b cut ↔
      ∀ e ∈ t.frame.directions, Live a t b.claims.notice.time e → ¬Lasts a k e := by
  obtain ⟨sent,role,⟨u,j,i,p,early,aliases,_⟩,later⟩ := (records_iff ..).mp ok
  cases Option.some.inj (i.symm.trans spec)
  cases Option.some.inj (p.symm.trans seen)
  have c := criterion sent (later rfl) role spec seen early aliases .same
  simp only [c,shared_iff _ _ _ _ (inOrder sent seen),not_exists,not_and]

end Dogma.Offset.Mandates
