import Dogma.RiskBySubjectProof



set_option autoImplicit false
namespace Dogma.Cession.NoticeRisk.Subject.Known
open Mail

def Extends (m : Move) (t : Moment) (f g : Post) :=
  g.inventory = .yes ∧ ConsistentDates g.box m t ∧
  (∀ l ∈ f.letters, l ∈ g.letters) ∧ (∀ p ∈ f.papers, p ∈ g.papers) ∧
  (f.inventory = .yes → g = f)

theorem witness {m t} {f : Post} (d : ConsistentDates f.box m t) :
    Extends m t f {f with inventory:=.yes} := by
  refine ⟨rfl,d,fun _ h => h,fun _ h => h,?_⟩
  intro h
  cases f
  simp_all only

theorem allPriors {m t} {f : Post} (d : ConsistentDates f.box m t) :
    Prior m t f ↔ ∀ g, Extends m t f g → Prior m t g := by
  constructor
  · rintro ⟨l,u,k⟩ g a
    exact ⟨l,a.2.2.1 l u,k⟩
  intro p
  exact p {f with inventory:=.yes} (witness d)

def removed (x : Passing) (t : Moment) (f : Post) :=
  (act x).isSome && x.m.date.earlier t && f.inventory != .conflict &&
    sequenceOK f.box x.m t && priorDelivery f.box t x.m

def Verified (x : Passing) (t : Moment) (f : Post) :=
  Ready x t ∧ f.inventory ≠ .conflict ∧ ConsistentDates f.box x.m t ∧ Prior x.m t f

theorem removed_iff (x t f) : removed x t f = true ↔ Verified x t f := by
  have h : (act x).isSome = true ↔ ∃ s, Change x.r (event x) x.m.date x.permission s := by
    simp only [←change_iff]
    change (act x).isSome = true ↔ ∃ s, act x = some s
    cases act x <;> simp
  simp only [removed,Verified,Ready,Bool.and_eq_true,h,sequence_iff,←prior_iff,bne_iff_ne,
    and_assoc]

theorem every (x t f) :
    removed x t f = true ↔
    Ready x t ∧ f.inventory ≠ .conflict ∧ ConsistentDates f.box x.m t ∧
    ∀ g, Extends x.m t f g → ∃ z, inspect x t g = some z ∧ z.bearer = none := by
  rw [removed_iff]
  constructor
  · rintro ⟨r,k,d,p⟩
    refine ⟨r,k,d,fun g a => ?_⟩
    have prior := (allPriors d).mp p g a
    have i := (inspect_iff ..).mpr ⟨r,⟨a.1,a.2.1,.inr prior⟩,rfl⟩
    exact ⟨_,i,(Subject.removed_iff i).mpr prior⟩
  rintro ⟨r,k,d,h⟩
  refine ⟨r,k,d,(allPriors d).mpr (fun g a => ?_)⟩
  obtain ⟨z,e,w⟩ := h g a
  exact (Subject.removed_iff e).mp w

theorem previous {x t f z} (ok : inspect x t f = some z) :
    removed x t f = true ↔ z.bearer = none := by
  obtain ⟨r,⟨a,d,_⟩,_⟩ := (inspect_iff ..).mp ok
  rw [removed_iff,Subject.removed_iff ok]
  exact ⟨fun h => h.2.2.2,fun p => ⟨r,by rw [a]; decide,d,p⟩⟩

def oldPay (x : Passing) (f : Post) (y : Item Delivery) :=
  removed x y.time f && (act x).any (fun s => s.prior.b.units == 0) &&
    x.m.id != y.uid && x.r.b.direct y

def Allocation (x : Passing) (y : Item Delivery) :=
  (∃ s, Change x.r (event x) x.m.date x.permission s ∧ s.prior.b.units = 0) ∧
    x.m.id ≠ y.uid ∧ Qualifies x.r.b y

theorem pay_iff (x f y) : oldPay x f y = true ↔ Verified x y.time f ∧ Allocation x y := by
  have h : (act x).any (fun s => s.prior.b.units == 0) = true ↔
      ∃ s, Change x.r (event x) x.m.date x.permission s ∧ s.prior.b.units = 0 := by
    simp only [←change_iff]
    change (act x).any _ = true ↔ ∃ s, act x = some s ∧ _
    cases act x <;> simp [Option.any]
  simp only [oldPay,Allocation,Bool.and_eq_true,h,removed_iff,bne_iff_ne,direct_iff,and_assoc]

theorem zero (x f y) :
    oldPay x f y = true ↔
    Ready x y.time ∧ f.inventory ≠ .conflict ∧ ConsistentDates f.box x.m y.time ∧
    ∀ g, Extends x.m y.time f g → ∃ z e, effect x g y = some (z,e) ∧
      e.event = y ∧ e.actualHolder = x.m.next ∧ e.credited = 0 ∧ e.balance = x.r.b.units ∧
      e.unapplied = y.what.units := by
  rw [pay_iff,←removed_iff,every]
  constructor
  · rintro ⟨⟨r,a,d,k⟩,b,i,p⟩
    refine ⟨r,a,d,fun g e => ?_⟩
    obtain ⟨z,h,v⟩ := k g e
    have q := (effect_iff ..).mpr ⟨h,b,i,p,rfl⟩
    obtain ⟨c,t,_,w,u,l,_⟩ := bearing q
    have n := l.mpr v
    exact ⟨_,_,q,t,c,n,by omega,by omega⟩
  rintro ⟨r,a,d,k⟩
  obtain ⟨z,e,h,_⟩ := k _ (witness d)
  obtain ⟨_,b,i,p,_⟩ := (effect_iff ..).mp h
  refine ⟨⟨r,a,d,fun g u => ?_⟩,b,i,p⟩
  obtain ⟨z,e,h,_,_,n,_⟩ := k g u
  exact ⟨_,((effect_iff ..).mp h).1,(bearing h).2.2.2.2.2.1.mp n⟩
end Dogma.Cession.NoticeRisk.Subject.Known
