import Dogma.WaiverPaths
set_option autoImplicit false

namespace Dogma.Mercy.WaiverPaths
open Notice (Sheet Accounting arithmetic measure)



def account (f : File) (c : Moment) : Option (Option Moment × Sheet) :=
  if check f c then
    let n := f.proposed.original.units
    let u := paid f c
    match trigger f c with
    | some t => some (some t, measure n (paid f t) u f.proposed.agreement.remission)
    | none => some (none, measure n 0 u 0)
  else none

theorem inspect_iff (f c) : account f c=none ↔ ¬Usable f c := by
  rw [←check_iff]
  cases h : check f c <;> cases e : trigger f c <;> simp [account,h,e]

theorem granted_iff (f c t z) : account f c=some (some t,z) ↔
    Usable f c ∧ FirstAt f c t ∧ Accounting f.proposed.original.units
      (paid f t) (paid f c) f.proposed.agreement.remission z := by
  by_cases v : Usable f c
  · rw [← first_iff f c t v,←arithmetic,and_iff_right v]
    cases h : trigger f c <;> simp [account,(check_iff ..).mpr v,h]
    rintro rfl
    rfl
  simp [v,(inspect_iff ..).mpr v]

theorem pending_iff (f c z) : account f c=some (none,z) ↔
    Usable f c ∧ NoTrigger f c ∧ Accounting f.proposed.original.units 0 (paid f c) 0 z := by
  rw [←check_iff,←absent_iff,←arithmetic]
  cases v : check f c <;> cases h : trigger f c <;> simp [account,v,h]

theorem once {f c t z} (h : account f c=some (some t,z)) :
    z.forgiven=min (f.proposed.original.units-paid f t) f.proposed.agreement.remission ∧
    z.forgiven<f.proposed.original.units ∧
    z.forgiven+z.received+z.stillDue=f.proposed.original.units ∧
    z.received+z.excess=paid f c ∧ (z.stillDue=0 ∨ z.excess=0) := by
  obtain ⟨v,_,a⟩ := (granted_iff ..).mp h
  have limit := v.2.1.2.2.2
  unfold Accounting at a
  omega


def release (f : File) (c : Moment) : Option (Moment × Nat) := do
  let (o,z) ← account f c
  let t ← o
  if 0<z.forgiven then some (t,z.forgiven) else none

theorem release_iff (f c t n) : release f c=some (t,n) ↔
    Usable f c ∧ FirstAt f c t ∧ 0<n ∧
    n=min (f.proposed.original.units-paid f t) f.proposed.agreement.remission := by
  have main : release f c=some (t,n) ↔
      ∃ z, account f c=some (some t,z) ∧ 0<z.forgiven ∧ z.forgiven=n := by
    cases h : account f c with
    | none => simp [release,h]
    | some p =>
      obtain ⟨o,z⟩ := p
      cases o with
      | none => simp [release,h]
      | some s =>
        by_cases u : 0<z.forgiven <;> simp [release,h,u,and_assoc]
  rw [main]
  constructor
  · rintro ⟨z,a,g,rfl⟩
    obtain ⟨v,w,_⟩ := (granted_iff ..).mp a
    exact ⟨v,w,g,(once a).1⟩
  · rintro ⟨v,w,g,rfl⟩
    exact ⟨_,(granted_iff ..).mpr ⟨v,w,(arithmetic ..).mp rfl⟩,g,rfl⟩

theorem birth_iff (f c t) : (∃ n, release f c=some (t,n)) ↔
    Usable f c ∧ FirstAt f c t ∧ paid f t<f.proposed.original.units := by
  simp only [release_iff]
  constructor
  · rintro ⟨n,v,w,p,e⟩
    exact ⟨v,w,by omega⟩
  · rintro ⟨v,w,p⟩
    have := v.2.1.2.2.1
    exact ⟨_,v,w,Nat.lt_min.mpr ⟨Nat.sub_pos_of_lt p,this⟩,rfl⟩



theorem stable {f c d t z} (h : account f c=some (some t,z))
    (le : c.through d=true) (v : Usable f d) :
    ∃ w, account f d=some (some t,w) ∧ w.forgiven=z.forgiven ∧
      w.stillDue=z.stillDue-(paid f d-paid f c) ∧
      w.excess=z.excess+(paid f d-paid f c-z.stillDue) := by
  have u := later le ((granted_iff ..).mp h).2.1
  obtain ⟨w,g⟩ : ∃ w, account f d=some (some t,w) :=
    ⟨_,(granted_iff ..).mpr ⟨v,u,(arithmetic ..).mp rfl⟩⟩
  have m : paid f c≤paid f d := cut_monotone _ _ _ _ le
  have a := once h
  have b := once g
  exact ⟨w,g,by omega⟩



theorem allocation {f c t z} (h : account f c=some (some t,z)) :
    let pre := paid f t
    let post := paid f c-pre
    let left := f.proposed.original.units-pre-z.forgiven
    z.received=min f.proposed.original.units pre+min left post ∧
    z.excess=(pre-f.proposed.original.units)+(post-left) ∧ z.stillDue=left-post := by
  have le := ((granted_iff ..).mp h).2.1.2.2.1
  have m : paid f t≤paid f c := cut_monotone _ _ _ _ le
  have a := once h
  dsimp only
  omega


theorem no_release_iff (f c) (v : Usable f c) : release f c=none ↔
    NoTrigger f c ∨ ∃ t, FirstAt f c t ∧ f.proposed.original.units≤paid f t := by
  constructor
  · intro h
    cases a : trigger f c with
    | none => exact .inl ((absent_iff ..).mp a)
    | some t =>
      have w := (first_iff _ _ _ v).mp a
      refine .inr ⟨t,w,Nat.le_of_not_gt ?_⟩
      intro lt
      obtain ⟨n,g⟩ := (birth_iff ..).mpr ⟨v,w,lt⟩
      rw [h] at g
      contradiction
  · intro k
    cases h : release f c with
    | none => rfl
    | some p =>
      obtain ⟨t,n⟩ := p
      obtain ⟨_,w,r⟩ := (birth_iff f c t).mp ⟨n,h⟩
      rcases k with a|⟨u,g,e⟩
      · have q := (absent_iff ..).mpr a
        rw [(first_iff _ _ _ v).mpr w] at q
        contradiction
      · rw [unique g w] at e
        omega

theorem before {f c t d} (w : FirstAt f c t) (v : Usable f d) (lt : d.earlier t=true) :
    account f d=some (none,measure f.proposed.original.units 0 (paid f d) 0) := by
  refine (pending_iff ..).mpr ⟨v,?_,(arithmetic ..).mp rfl⟩
  intro _ e m l g
  have r := w.2.2.1
  have u : e.time.through c=true := by
    simp only [Moment.through_iff,Moment.before_iff] at l lt r ⊢
    omega
  have j := w.2.2.2.2 e m u g
  simp only [Moment.through_iff,Moment.before_iff] at l lt j
  omega




theorem rearrange (f : File) (c : Moment) (xs ys : Rows)
    (v : Usable {f with events:=xs} c) (u : Usable {f with events:=ys} c)
    (mem : ∀ e, e ∈ xs ↔ e ∈ ys) (cash : Milestones.money xs=Milestones.money ys) :
    account {f with events:=xs} c=account {f with events:=ys} c := by
  have active (t : Moment) :
      FirstAt {f with events:=xs} c t ↔ FirstAt {f with events:=ys} c t := by
    simp only [FirstAt,Agreed,Milestones.Signed,Enough,Act,Paid,cash,mem]
  have eq : trigger {f with events:=xs} c=trigger {f with events:=ys} c := by
    have same (t) : trigger {f with events:=xs} c=some t ↔
        trigger {f with events:=ys} c=some t := by
      rw [first_iff _ _ _ v,first_iff _ _ _ u,active]
    cases l : trigger {f with events:=xs} c with
    | some t => exact ((same _).mp l).symm
    | none =>
      cases r : trigger {f with events:=ys} c with
      | none => rfl
      | some t => exact l.symm.trans ((same _).mpr r)
  simp only [account,(check_iff ..).mpr v,(check_iff ..).mpr u,eq,paid,cash]

open Milestones (Action Confirmation lift money) in
theorem simultaneous (f : File) (c : Moment) (pre post : Rows)
    (x : Item Delivery) (uid deal : Nat) (a : Confirmation) (s : Evidence) :
    let y : Item Action := ⟨uid,deal,x.time,.event a s⟩
    let l := {f with events:=pre ++ lift x::y::post}
    let r := {f with events:=pre ++ y::lift x::post}
    Usable l c → Usable r c → account l c=account r c := by
  intro y l r v u
  apply rearrange f c _ _ v u
  · intro e
    simp only [Joint.append,List.mem_cons]
    exact or_congr Iff.rfl (or_left_comm)
  · clear v u l r
    induction pre with
    | nil => rfl
    | cons z zs ih =>
      cases h : z.what <;> simp only [List.cons_append,money,h] <;>
        first | exact ih | exact congrArg (List.cons _) ih


section Legacy
open Milestones (Conditions signing posted posted_iff)



theorem atSigning {f c} (v : Usable f c) :
    ¬ Conditions f.toBook c f.proposed.agreement.signed := by
  intro a
  have len := v.2.1.2.1
  cases d : f.proposed.extra with
  | nil => simp [d] at len
  | cons x xs =>
    obtain ⟨e,m,l,w,_⟩ := a.2.2 x (by rw [d]; exact .head _)
    have b := (v.2.2.2.2.2 e m l).2.1
    simp only [Moment.through_iff,Moment.before_iff] at b w
    omega

theorem legacyFirst {f c} (v : Usable f c) (p : f.proposedLink=.together)
    (q : f.acceptedLink=.together) (t : Moment) :
    FirstAt f c t ↔ Milestones.First f.toBook c t := by
  constructor
  · rintro ⟨⟨_,s⟩,⟨e,m,rfl⟩,l,a,u⟩
    refine ⟨s,⟨e,.tail _ ((posted_iff ..).mpr ⟨m,l⟩),rfl⟩,
      (together_iff p l).mp a,?_⟩
    intro y n g
    rcases List.mem_cons.mp n with rfl|n
    · exact False.elim (atSigning v g)
    obtain ⟨k,h⟩ := (posted_iff ..).mp n
    exact u _ k h ((together_iff p h).mpr g)
  · rintro ⟨s,⟨e,m,rfl⟩,a,u⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact False.elim (atSigning v a)
    obtain ⟨k,l⟩ := (posted_iff ..).mp m
    refine ⟨⟨p.trans q.symm,s⟩,⟨e,k,rfl⟩,l,(together_iff p l).mpr a,?_⟩
    intro y n h g
    exact u _ (.tail _ ((posted_iff ..).mpr ⟨n,h⟩)) ((together_iff p h).mp g)



theorem legacy {f c} (v : Usable f c) (old : Milestones.Valid f.toBook c)
    (p : f.proposedLink=.together) (q : f.acceptedLink=.together) :
    account f c=Milestones.account f.toBook c := by
  have same (t) : trigger f c=some t ↔ Milestones.whenDone f.toBook c=some t := by
    rw [first_iff _ _ _ v,legacyFirst v p q,Milestones.first _ _ _ old]
  have total := paid_eq f (c:=c) (t:=c) (by simp [Moment.through])
  simp only [account,Milestones.account,(check_iff ..).mpr v,
    (Milestones.valid_iff ..).mpr old,if_true,total]
  cases a : trigger f c with
  | none =>
    cases b : Milestones.whenDone f.toBook c with
    | none => rfl
    | some t =>
      have := (same t).mpr b
      rw [a] at this
      contradiction
  | some t =>
    have d := ((first_iff _ _ _ v).mp a).2.2.1
    simp only [(same t).mp a,paid_eq f d]
end Legacy

end Dogma.Mercy.WaiverPaths
