import Dogma.WaiverPathsLast
set_option autoImplicit false
namespace Dogma.Mercy.WaiverPaths.Inclusive
open Milestones
open Notice (Sheet Accounting arithmetic measure)




def inspect (f : File) (c : Moment) :=
  let r := f.proposed
  let es := posted f.toBook c
  valid (header f) c && decide (0<r.threshold ∧ r.extra.length=1 ∧
    0<r.agreement.remission ∧ r.agreement.remission≤r.original.units) &&
    (match r.original.object with | .money _ => true | _ => false) &&
    r.original.conduct==.doAct && ordered es &&
    es.all fun e => e.uid != r.agreement.id && r.agreement.signed.earlier e.time && line r e

def Ready (f : File) (c : Moment) :=
  let r := f.proposed
  Valid (header f) c ∧
  (0<r.threshold ∧ r.extra.length=1 ∧ 0<r.agreement.remission ∧
    r.agreement.remission≤r.original.units) ∧
  (∃ u, r.original.object=.money u) ∧ r.original.conduct=.doAct ∧
  Chronological (posted f.toBook c) ∧
  ∀ e ∈ f.events, e.time.through c=true →
    e.uid≠r.agreement.id ∧ r.agreement.signed.earlier e.time=true ∧ Fact r e

theorem inspect_iff (f c) : inspect f c=true ↔ Ready f c := by
  have currency (o : Object) :
      (match o with | .money _ => true | _ => false)=true ↔ ∃ u, o=.money u := by
    cases o <;> simp
  simp only [inspect,Ready,Bool.and_eq_true,valid_iff,decide_eq_true_eq,currency,
    beq_iff_eq,ordered_iff,List.all_eq_true,posted_iff,bne_iff_ne,line_iff,and_assoc,and_imp]

theorem previous (f c) : Usable f c ↔ Ready f c ∧
    f.proposed.agreement.remission < f.proposed.original.units := by
  constructor
  · rintro ⟨h,⟨k,m,u,l⟩,w⟩
    exact ⟨⟨h,⟨k,m,u,Nat.le_of_lt l⟩,w⟩,l⟩
  · rintro ⟨⟨h,⟨k,m,u,_⟩,w⟩,l⟩
    exact ⟨h,⟨k,m,u,l⟩,w⟩

theorem atEvent (f c t) (v : Ready f c) :
    trigger f c=some t ↔ FirstAt f c t := by
  unfold trigger FirstAt
  rw [←signed_iff]
  split
  · rename_i h
    rw [and_iff_right h,earliest_iff _ _ _ v.2.2.2.2.1]
    simp only [posted_iff,test_iff,and_imp]
    constructor
    · rintro ⟨⟨e,⟨m,l⟩,rfl⟩,k,w⟩
      exact ⟨⟨e,m,rfl⟩,l,k,w⟩
    · rintro ⟨⟨e,m,rfl⟩,l,k,w⟩
      exact ⟨⟨e,⟨m,l⟩,rfl⟩,k,w⟩
  · rename_i h
    simp [h]

def assess (f : File) (c : Moment) : Option (Option Moment × Sheet) :=
  if inspect f c then
    let n := f.proposed.original.units
    let u := paid f c
    match trigger f c with
    | some t => some (some t, measure n (paid f t) u f.proposed.agreement.remission)
    | none => some (none, measure n 0 u 0)
  else none

theorem old (f : File) (c : Moment) :
    account f c = if f.proposed.agreement.remission < f.proposed.original.units
      then assess f c else none := by
  unfold account assess
  have equiv : check f c = true ↔ inspect f c = true ∧
      f.proposed.agreement.remission < f.proposed.original.units := by
    rw [check_iff,previous,inspect_iff]
  by_cases h : f.proposed.agreement.remission < f.proposed.original.units
  · rw [if_pos h]
    by_cases v : inspect f c = true
    · rw [if_pos (equiv.mpr ⟨v,h⟩),if_pos v]
      cases trigger f c <;> rfl
    · rw [if_neg (fun x => v (equiv.mp x).1),if_neg v]
  · rw [if_neg h,if_neg (fun x => h (equiv.mp x).2)]

theorem rejected (f c) : assess f c=none ↔ ¬Ready f c := by
  rw [←inspect_iff]
  cases h : inspect f c <;> cases e : trigger f c <;> simp [assess,h,e]

theorem granted (f c t z) : assess f c=some (some t,z) ↔
    Ready f c ∧ FirstAt f c t ∧ Accounting f.proposed.original.units
      (paid f t) (paid f c) f.proposed.agreement.remission z := by
  by_cases v : Ready f c
  · rw [←atEvent f c t v,←arithmetic,and_iff_right v]
    cases h : trigger f c <;> simp [assess,(inspect_iff ..).mpr v,h]
    rintro rfl
    rfl
  simp [v,(rejected ..).mpr v]

theorem pending (f c z) : assess f c=some (none,z) ↔
    Ready f c ∧ NoTrigger f c ∧ Accounting f.proposed.original.units 0 (paid f c) 0 z := by
  rw [←inspect_iff,←absent_iff,←arithmetic]
  cases v : inspect f c <;> cases h : trigger f c <;> simp [assess,v,h]



theorem remaining {f c t z} (h : assess f c=some (some t,z))
    (full : f.proposed.agreement.remission = f.proposed.original.units) :
    z.forgiven = f.proposed.original.units - paid f t ∧
    (0 < z.forgiven ↔ paid f t < f.proposed.original.units) ∧
    z.stillDue = 0 ∧ z.received = min (paid f t) f.proposed.original.units ∧
    z.excess = paid f c - min (paid f t) f.proposed.original.units := by
  obtain ⟨_,first,a⟩ := (granted ..).mp h
  have m : paid f t ≤ paid f c := cut_monotone _ _ _ _ first.2.2.1
  unfold Accounting at a
  omega

end Dogma.Mercy.WaiverPaths.Inclusive
