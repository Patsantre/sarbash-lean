import Dogma.SetoffLane




set_option autoImplicit false

namespace Dogma.Offset.Mandates
open Delegated.Terms.Prospect.Draft.Apart
open Foreign (Tender)

abbrev Paper := Item Actor.Order




structure Acts where
  key : Key → Key := id
  revoked : Key → Option Moment := fun _ => none

def coherent (a : Acts) (xs : List Paper) :=
  xs.all fun e => xs.all fun f =>
    e.uid == f.uid || a.key e.uid != a.key f.uid || (e.deal == f.deal && e.what == f.what)

def Coherent (a : Acts) (xs : List Paper) :=
  ∀ e ∈ xs, ∀ f ∈ xs, e.uid ≠ f.uid → a.key e.uid = a.key f.uid →
    e.deal = f.deal ∧ e.what = f.what

theorem coherent_iff (a xs) : coherent a xs=true ↔ Coherent a xs := by
  have rule (x y z : Prop) [Decidable x] [Decidable y] :
      (x ∨ ¬y ∨ z) ↔ (¬x → y → z) := by
    by_cases h : x <;> by_cases k : y <;> simp [h,k]
  simp only [coherent,Coherent,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,bne_iff_ne,or_assoc,Ne,rule]

def Lasts (a : Acts) (m : Moment) (e : Paper) :=
  ∀ u, a.revoked (a.key e.uid)=some u → m.earlier u=true

def Live (a : Acts) (t : Tender) (m : Moment) (e : Paper) :=
  Actor.Instruction t.frame.principal (atSend m t).frame.proposal e ∧ Lasts a m e

def alive (a : Acts) (t : Tender) (m : Moment) (e : Paper) :=
  Lane.fits m t e && (a.revoked (a.key e.uid)).all (m.earlier ·)

theorem alive_iff (a t m e) : alive a t m e=true ↔ Live a t m e := by
  cases h : a.revoked (a.key e.uid) <;>
    simp [alive,Live,Lasts,Lane.instructions,h,Option.all]

def Has (a : Acts) (t : Tender) (m : Moment) :=
  ∃ e ∈ t.frame.directions, Live a t m e

def Fixed (a : Acts) (t : Tender) (s r : Moment) :=
  ∀ e ∈ t.frame.directions, Live a t r e ↔ Live a t s e

def Shared (a : Acts) (t : Tender) (s r : Moment) :=
  ∃ e ∈ t.frame.directions, ∃ f ∈ t.frame.directions,
    Live a t s e ∧ Live a t r f ∧ a.key e.uid = a.key f.uid

inductive Mode where
  | strict
  | same
  | enough
  deriving DecidableEq, Repr

def Allows (a : Acts) (t : Tender) (s r : Moment) : Mode → Prop
  | .strict => Has a t s ∧ Fixed a t s r
  | .same => Shared a t s r
  | .enough => Has a t s ∧ Has a t r

def test (a : Acts) (t : Tender) (s r : Moment) : Mode → Bool
  | .strict => t.frame.directions.any (alive a t s) &&
      t.frame.directions.all (fun e => alive a t r e == alive a t s e)
  | .same => t.frame.directions.any fun e => alive a t s e &&
      t.frame.directions.any fun f => alive a t r f && a.key e.uid == a.key f.uid
  | .enough => t.frame.directions.any (alive a t s) && t.frame.directions.any (alive a t r)

theorem test_iff (a t s r w) : test a t s r w=true ↔ Allows a t s r w := by
  have eq (x y : Bool) : (x == y)=true ↔ (x=true ↔ y=true) := by
    cases x <;> cases y <;> decide
  cases w <;> simp only [test,Allows,Has,Shared,Fixed,Bool.and_eq_true,List.any_eq_true,
    List.all_eq_true,eq,alive_iff,beq_iff_eq]
  constructor
  · rintro ⟨e,i,l,f,j,u,k⟩
    exact ⟨e,i,f,j,l,u,k⟩
  · rintro ⟨e,i,f,j,l,u,k⟩
    exact ⟨e,i,l,f,j,u,k⟩

theorem strict_same {a t s r} (h : Allows a t s r .strict) : Allows a t s r .same := by
  obtain ⟨⟨e,i,g⟩,u⟩ := h
  exact ⟨e,i,e,i,g,(u e i).mpr g,rfl⟩

theorem same_enough {a t s r} (h : Allows a t s r .same) : Allows a t s r .enough := by
  obtain ⟨e,i,f,j,u,v,_⟩ := h
  exact ⟨⟨e,i,u⟩,f,j,v⟩

theorem later {a t s r e} (d : Moment.through s r=true) (h : Live a t s e) :
    Live a t r e ↔ Lasts a r e := by
  refine ⟨And.right,fun k => ⟨?_,k⟩⟩
  obtain ⟨⟨x,y,z,b,c,u,f⟩,_⟩ := h
  refine ⟨x,y,z,b,c,?_,f⟩
  change e.time.through s=true at u
  change e.time.through r=true
  simp only [Moment.through_iff] at *
  omega



theorem shared_iff (a t s r) (d : Moment.through s r=true) :
    Allows a t s r .same ↔
      ∃ e ∈ t.frame.directions, Live a t s e ∧ Lasts a r e := by
  constructor
  · rintro ⟨e,i,f,_,h,g,k⟩
    exact ⟨e,i,h,fun u p => g.2 u (by rw [← k]; exact p)⟩
  · rintro ⟨e,i,h,g⟩
    exact ⟨e,i,e,i,h,(later d h).mpr g,rfl⟩



theorem strict_iff (a t s r) (d : Moment.through s r=true) :
    Allows a t s r .strict ↔ Has a t s ∧
      (∀ e ∈ t.frame.directions, Live a t s e → Lasts a r e) ∧
      (∀ e ∈ t.frame.directions, Live a t r e → e.time.through s=true) := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨h,fun e i g => ((k e i).mpr g).2,fun e i g => ((k e i).mp g).1.2.2.2.2.2.1⟩
  · rintro ⟨h,keep,old⟩
    refine ⟨h,fun e i => ⟨fun g => ?_,fun g => (later d g).mpr (keep e i g)⟩⟩
    have before := old e i g
    obtain ⟨⟨x,y,z,b,c,_,f⟩,v⟩ := g
    refine ⟨⟨x,y,z,b,c,before,f⟩,?_⟩
    intro u p
    have q := v u p
    simp only [Moment.through_iff,Moment.before_iff] at d q ⊢
    omega

theorem plain (t m e) : Live {} t m e ↔
    Actor.Instruction t.frame.principal (atSend m t).frame.proposal e := by
  simp [Live,Lasts]

theorem lane_iff (t s r) : Fixed {} t s r ↔ Lane.Unchanged r (atSend s t) := by
  simp only [Fixed,plain]
  rfl

theorem withoutRevocation (t s r) (d : Moment.through s r=true) :
    (Allows {} t s r .same ↔ Has {} t s) ∧
    (Allows {} t s r .enough ↔ Has {} t s) := by
  have h : Allows {} t s r .same ↔ Has {} t s := by
    rw [shared_iff _ _ _ _ d]
    simp [Has,Lasts]
  exact ⟨h,And.left,fun u => same_enough (h.mpr u)⟩



theorem separating (t s r e) (d : Moment.through s r=true) (h : Has {} t s)
    (i : e ∈ t.frame.directions) (f : Live {} t r e) (u : e.time.through s ≠ true) :
    ¬ Allows {} t s r .strict ∧ Allows {} t s r .same ∧ Allows {} t s r .enough := by
  have k := (withoutRevocation t s r d).1.mpr h
  exact ⟨fun p => u (((strict_iff _ _ _ _ d).mp p).2.2 e i f),k,same_enough k⟩

end Dogma.Offset.Mandates
