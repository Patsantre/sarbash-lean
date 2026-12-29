import Dogma.InsuranceOrigin
set_option autoImplicit false
namespace Dogma.Cession.Policy.Insurance
open Liability



def seen (xs : List Tranche) (t : Moment) :=
  xs.filter (fun x => x.receipt.time.through t)

theorem seen_iff (xs t x) :
    x∈seen xs t ↔ x∈xs ∧ x.receipt.time.through t=true := by
  simp [seen,List.mem_filter]

def known (t : Moment) : List Tranche → List Tranche
  | [] => []
  | x::xs => if x.known.through t then x::known t xs else []

inductive Until (t : Moment) : List Tranche → List Tranche → Prop
  | nil : Until t [] []
  | wait {x : Tranche} {xs : List Tranche} :
      x.known.through t=false → Until t (x::xs) []
  | next {x : Tranche} {xs ys} :
      x.known.through t=true → Until t xs ys → Until t (x::xs) (x::ys)

theorem known_iff (t xs ys) : known t xs=ys ↔ Until t xs ys := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      cases h : x.known.through t with
      | false => simpa [known,h] using Until.wait (xs:=xs) h
      | true => simpa [known,h] using Until.next h ih
  · intro p
    induction p with
    | nil => rfl
    | wait e => simp [known,e]
    | next e _ ih => simp [known,e,ih]

theorem prior {t xs x} (h : x∈known t xs) :
    x∈xs ∧ x.known.through t=true := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [known] at h; split at h
    · next a =>
      rcases List.mem_cons.mp h with rfl|m
      · exact ⟨by simp,a⟩
      · exact ⟨List.mem_cons_of_mem _ (ih m).1,(ih m).2⟩
    · cases h

theorem all_iff (t xs) :
    known t xs=xs ↔ ∀ x ∈ xs, x.known.through t=true := by
  constructor
  · intro e x m; exact (prior (show x∈known t xs by rw [e];exact m)).2
  · intro h
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [known,if_pos (h x (by simp)),ih (fun z m => h z (List.mem_cons_of_mem _ m))]

theorem initial (t xs) :
    ∃ tail, xs=known t xs ++ tail ∧
      ∀ y ys, tail=y::ys → y.known.through t=false := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨tail,e,n⟩ := ih
    rw [known]
    split
    · exact ⟨tail,congrArg (List.cons x) e,n⟩
    · next h =>
      refine ⟨x::xs,rfl,?_⟩
      intro y ys z
      cases z
      exact Bool.eq_false_iff.mpr h

theorem portion (t f y n xs) :
    ∃ more, ledger f y n xs=ledger f y n (known t xs) ++ more := by
  induction xs generalizing n with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    rw [known]
    split
    · obtain ⟨more,h⟩ := ih (rest y n x.receipt.what.units)
      exact ⟨more,by simp [ledger,h]⟩
    · exact ⟨_,rfl⟩

theorem before_future (t xs ys) (late : ∀ x∈ys, x.receipt.time.through t=false) :
    seen (xs++ys) t=seen xs t := by
  have k : seen ys t=[] := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      have u := ih (fun y m => late y (List.mem_cons_of_mem _ m))
      simp [seen] at u ⊢
      simp [List.filter,late x (by simp),u]
  induction xs with
  | nil => exact k
  | cons x xs ih =>
    unfold seen at ih ⊢
    simp [List.filter,ih]



theorem cutoff (xs : List Tranche) (t : Moment) :
    ∃ u, t.through u=true ∧ ∀ x∈xs, x.known.through u=true := by
  induction xs generalizing t with
  | nil => exact ⟨t,by simp [Moment.through_iff],by simp⟩
  | cons x xs ih =>
    obtain ⟨u,h,g⟩ := ih ⟨t.day+x.known.day+1,0⟩
    simp only [Moment.through_iff] at h
    refine ⟨u,?_,?_⟩
    · rw [Moment.through_iff]; omega
    · intro y m
      rcases List.mem_cons.mp m with rfl|w
      · rw [Moment.through_iff]; omega
      · exact g y w

end Dogma.Cession.Policy.Insurance
