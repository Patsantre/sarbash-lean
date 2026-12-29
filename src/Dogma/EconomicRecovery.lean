import Dogma.EconomicHarm
set_option autoImplicit false
namespace Dogma.Injury.Restitution



inductive Aim where
  | restore
  | punish
  | indeterminate
  deriving DecidableEq, Repr

def review (v : Reading) (f : File) :=
  (fun p : Bond × Nat => settle p.1.units p.2) <$> accounts v f

def request (v : Reading) (f : File) (aim : Aim) (n : Nat) : Evidence :=
  match review v f,aim with
  | _,.punish => .no
  | some r,.restore => if 0<n ∧ n≤r.openAmount then .yes else .no
  | _,_ => .unknown

theorem review_iff (v f a) : review v f=some a ↔
    ∃ b, Accounted v f b ∧ Balances b.units (volumeOf f b) a := by
  rw [review,Option.map_eq_some]
  constructor
  · rintro ⟨⟨b,n⟩,g,e⟩
    obtain ⟨t,rfl⟩ := (accounts_iff ..).mp g
    exact ⟨_,t,(settle_iff ..).mp e⟩
  · rintro ⟨b,t,e⟩
    exact ⟨(b,_),(accounts_iff ..).mpr ⟨t,rfl⟩,(settle_iff ..).mpr e⟩

theorem request_iff (v f m n) : request v f m n=.yes ↔ m=.restore ∧
    0<n ∧ ∃ b, Accounted v f b ∧ volumeOf f b + n ≤ b.units := by
  have bound : (∃ a, review v f=some a ∧ 0<n ∧ n≤a.openAmount) ↔
      0<n ∧ ∃ b, Accounted v f b ∧ volumeOf f b + n ≤ b.units := by
    constructor
    · rintro ⟨a,h,t,u⟩
      obtain ⟨b,g,p⟩ := (review_iff ..).mp h
      exact ⟨t,b,g,by unfold Balances at p;omega⟩
    rintro ⟨t,b,g,h⟩
    refine ⟨settle b.units (volumeOf f b),(review_iff ..).mpr
      ⟨b,g,(settle_iff ..).mp rfl⟩,t,?_⟩
    exact Nat.le_sub_of_add_le' h
  rw [← bound]
  cases m <;> cases h : review v f <;> simp [request,h]

theorem sole (v f b n) (h : Accounted v f b) (l : f.routes=[]) :
    review v f=some (balance b f.cut f.entries) ∧
    (request v f .restore n=.yes ↔ 0<n ∧ volume b f.cut f.entries+n≤b.units) := by
  have amount : volumeOf f b=volume b f.cut f.entries := by
    unfold volumeOf
    generalize f.entries=es
    induction es with
    | nil => rfl
    | cons a as ih =>
      have test : accepted f b a=true ↔ a.time.through f.cut=true ∧ b.direct a=true := by
        simp [accepted,linked,channels,l]
      rw [volume]
      split
      · next e => rw [List.filter_cons_of_pos as (test.mpr e),List.map_cons,List.foldr_cons,ih];rfl
      · next e => rw [List.filter_cons_of_neg (p:=accepted f b) (a:=a) as (fun k => e (test.mp k)),ih,Nat.zero_add]
  have r : review v f=some (balance b f.cut f.entries) :=
    (review_iff ..).mpr ⟨b,h,(settle_iff ..).mp (by rw [amount];rfl)⟩
  refine ⟨r,?_⟩
  simp [request,r,balance,settle]
  omega

theorem frontier (v f b) (h : Accounted v f b) :
    let paid := volumeOf f b
    review v f=some (settle b.units paid) ∧
    (∀ n, request v f .restore n=.yes ↔ 0<n ∧ paid+n≤b.units) ∧
    (∀ n, request v f .punish n=.no) := by
  have r : accounts v f=some (b,volumeOf f b) := (accounts_iff ..).mpr ⟨h,rfl⟩
  have t : review v f=some (settle b.units (volumeOf f b)) := by rw [review,r];rfl
  refine ⟨t,?_,fun _ => by simp [request,t]⟩
  intro n
  rw [request_iff]
  constructor
  · rintro ⟨_,p,w,k,e⟩
    have q : w=b := Option.some.inj (k.1.symm.trans h.1)
    subst w
    exact ⟨p,e⟩
  · rintro ⟨p,e⟩
    exact ⟨rfl,p,b,h,e⟩

theorem noAddedGain (v f n) (h : request v f .restore n=.yes) :
    ∃ b, Accounted v f b ∧ volumeOf f b + n ≤ f.impact.loss.units ∧
      (∀ k, k>f.impact.loss.units-volumeOf f b → request v f .restore k=.no) := by
  obtain ⟨_,_,b,r,e⟩ := (request_iff ..).mp h
  have id := (remedy ..).mp r.1
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := id
  refine ⟨_,r,e,?_⟩
  intro k u
  have d := (frontier v f _ r).1
  simp only [request,d,settle,Redress.newDuty]
  simp only [Redress.newDuty] at u
  split <;> first | omega | rfl

end Dogma.Injury.Restitution
