import Dogma.InsuranceDamage
set_option autoImplicit false

namespace Dogma.Cession.Policy.Insurance.Batch
open Liability



def times (xs : List Tranche) := xs.map fun x => x.receipt.time

def chronological : List Moment → Bool
  | [] => true
  | u :: us => us.all u.through && chronological us

inductive Ordered : List Moment → Prop
  | nil : Ordered []
  | cons {u us} : (∀ v ∈ us, u.through v=true) → Ordered us → Ordered (u::us)

theorem chronological_iff (us) : chronological us=true ↔ Ordered us := by
  induction us with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons u us ih =>
    rw [chronological,Bool.and_eq_true,List.all_eq_true,ih]
    exact ⟨fun h => .cons h.1 h.2,fun h => by cases h with | cons a b => exact ⟨a,b⟩⟩



def ready (d : Insurance.File) (f : Claim) (xs : List Tranche) (u : Moment) :=
  decide (inspect d f [] u = .eligible) && chronological (times xs) &&
  Many.distinct (codes xs) && decide (given xs ≤ f.duty.units) &&
  xs.all (fun x => linked f x && x.receipt.time.through u)

def Fit (d : Insurance.File) (f : Claim) (xs : List Tranche) (u : Moment) :=
  Basis d f [] u ∧ Ordered (times xs) ∧ Many.Distinct (codes xs) ∧
  given xs ≤ f.duty.units ∧ ∀ x∈xs, Liability.Received f x ∧ x.receipt.time.through u=true

theorem ready_iff (d f xs u) : ready d f xs u=true ↔ Fit d f xs u := by
  simp only [ready, Fit, Bool.and_eq_true, decide_eq_true_eq, eligible_iff,
    chronological_iff, Many.distinct_iff, List.all_eq_true, linked_iff, and_assoc]

theorem noDouble {d f xs u} (h : Fit d f xs u) {x} (m : x∈xs) :
    Qualifies f.duty x.receipt ∧ ¬Qualifies f.right.b x.receipt :=
  another_debt h.1.1.2.1 (h.2.2.2.2 x m).1

private theorem suffix {α : Type} (as bs : List α) (m : Many.Distinct (as++bs)) :
    Many.Distinct bs := by
  induction as with
  | nil => exact m
  | cons a as ih => cases m with | cons _ k => exact ih k

private theorem strict (xs : List Tranche)
    (ids : Many.Distinct (xs.map fun x => x.receipt.uid)) :
    Trace.Admissible (xs.map Tranche.receipt) ↔
      Ordered (times xs) ∧ Many.Distinct (times xs) := by
  induction xs with
  | nil => exact ⟨fun _ => ⟨.nil,.nil⟩,fun _ => .nil⟩
  | cons a xs ih =>
    cases ids with
    | cons fresh tail =>
      simp only [List.map_cons]
      change _ ↔ Ordered (a.receipt.time :: times xs) ∧ Many.Distinct (a.receipt.time :: times xs)
      constructor
      · intro h
        cases h with
        | cons _ _ ok sep =>
          obtain ⟨ord,uniq⟩ := (ih tail).mp ok
          have early : ∀ v∈times xs, a.receipt.time.earlier v=true := by
            intro v hv
            obtain ⟨x,m,rfl⟩ := List.mem_map.mp hv
            exact (Moment.before_iff ..).mpr (sep _ (List.mem_map.mpr ⟨_,m,rfl⟩)).2
          refine ⟨.cons (fun v m => by simp [Moment.through,early v m]) ord, .cons ?_ uniq⟩
          intro m
          have b := early _ m
          simp [Moment.before_iff] at b
      · rintro ⟨ord,uniq⟩
        cases ord with
        | cons le ord =>
          cases uniq with
          | cons ne uniq =>
            refine .cons _ _ ((ih tail).mpr ⟨ord,uniq⟩) ?_
            intro y m
            obtain ⟨x,z,rfl⟩ := List.mem_map.mp m
            have tm : x.receipt.time∈times xs := List.mem_map.mpr ⟨_,z,rfl⟩
            have diff : a.receipt.time ≠ x.receipt.time := fun e => ne (e.symm ▸ tm)
            have b := le _ tm
            simp [Moment.through,diff] at b
            exact ⟨fun e => fresh (List.mem_map.mpr ⟨_,z,e.symm⟩),(Moment.before_iff ..).mp b⟩



theorem basis_iff (d f xs u) :
    Basis d f xs u ↔ Fit d f xs u ∧ Many.Distinct (times xs) := by
  constructor
  · rintro ⟨⟨time,link,ord,ids,lim,rows⟩,cert,resp,app⟩
    have h := (strict xs (suffix _ _ ids)).mp ord
    exact ⟨⟨⟨⟨time,link,.nil,.nil,Nat.zero_le _,by simp⟩,cert,resp,app⟩,
      h.1,ids,lim,rows⟩,h.2⟩
  · rintro ⟨⟨⟨⟨time,link,_⟩,cert,resp,app⟩,ord,ids,lim,rows⟩,uniq⟩
    exact ⟨⟨time,link,(strict xs (suffix _ _ ids)).mpr ⟨ord,uniq⟩,ids,lim,rows⟩,
      cert,resp,app⟩



def documented (t : Moment) (xs : List Tranche) :=
  xs.filter (fun x => x.known.through t)

theorem documented_iff (feed u t x) :
    x ∈ documented t (seen feed u) ↔
      x∈feed ∧ x.receipt.time.through u=true ∧ x.known.through t=true := by
  simp only [documented,List.mem_filter,seen_iff,and_assoc]

theorem documented_le (t xs) : given (documented t xs) ≤ given xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    unfold documented at *
    rw [List.filter,given]
    split
    · rw [given]; omega
    · omega

theorem afterAll {xs t} (h : ∀ x∈xs, x.known.through t=true) :
    documented t xs=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e := ih (fun a m => h a (List.mem_cons_of_mem _ m))
    unfold documented at *
    simp [List.filter,h x (by simp),e]



inductive Perm {α : Type} : List α → List α → Prop
  | nil : Perm [] []
  | cons (x : α) {xs ys} : Perm xs ys → Perm (x::xs) (x::ys)
  | swap (x y : α) (xs) : Perm (x::y::xs) (y::x::xs)
  | trans {xs ys zs} : Perm xs ys → Perm ys zs → Perm xs zs

namespace Perm
variable {α β : Type} {xs ys : List α}

theorem refl (xs : List α) : Perm xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons x ih

theorem mem (h : Perm xs ys) (x : α) : x∈xs ↔ x∈ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.mem_cons,ih]
  | swap => simp only [List.mem_cons,or_left_comm]
  | trans _ _ a b => exact a.trans b

theorem map (h : Perm xs ys) (f : α → β) : Perm (xs.map f) (ys.map f) := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih => exact .cons _ ih
  | swap => exact .swap ..
  | trans _ _ a b => exact .trans a b

theorem filter (h : Perm xs ys) (p : α → Bool) : Perm (xs.filter p) (ys.filter p) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih =>
    simp only [List.filter]
    split
    · exact .cons x ih
    · exact ih
  | swap x y xs =>
    cases a : p x <;> cases b : p y <;> simp only [List.filter,a,b,if_true,Bool.false_eq_true,
      if_false] <;> first | exact .refl _ | exact .swap ..
  | trans _ _ a b => exact .trans a b

theorem append (h : Perm xs ys) {as bs} (k : Perm as bs) :
    Perm (xs++as) (ys++bs) := by
  have left (l : List α) : Perm (l++as) (l++bs) := by
    induction l with
    | nil => exact k
    | cons _ _ ih => exact .cons _ ih
  refine .trans ?_ (left ys)
  induction h with
  | nil => exact .refl _
  | cons _ _ ih => exact .cons _ ih
  | swap => exact .swap ..
  | trans _ _ a b => exact .trans a b

theorem distinct [DecidableEq α] (h : Perm xs ys) :
    Many.distinct xs=true ↔ Many.distinct ys=true := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [Many.distinct,Bool.and_eq_true,decide_eq_true_eq,
      ih,h.mem x]
  | swap x y xs =>
    simp only [Many.distinct,Bool.and_eq_true,decide_eq_true_eq,List.mem_cons,not_or]
    exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨Ne.symm a,c⟩,b,d⟩,fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨Ne.symm a,c⟩,b,d⟩⟩
  | trans _ _ a b => exact a.trans b

theorem cash {as bs : List Tranche} (h : Perm as bs) : given as=given bs := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [given,given,ih]
  | swap => simp only [given,Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b
end Perm

def Together (xs ys : List Tranche) := Perm xs ys ∧ times xs=times ys

theorem exchange (x y : Tranche) (xs) (e : x.receipt.time=y.receipt.time) :
    Together (x::y::xs) (y::x::xs) :=
  ⟨.swap ..,by simp [times,e]⟩

theorem onCut {xs ys} (h : Together xs ys) (u) : Together (seen xs u) (seen ys u) := by
  have same (zs) : times (seen zs u)=(times zs).filter (fun v => v.through u) := by
    induction zs with
    | nil => rfl
    | cons x xs ih =>
      unfold times seen at *
      simp only [List.filter,List.map_cons]
      split <;> simp [ih]
  exact ⟨h.1.filter _, by rw [same,same,h.2]⟩

theorem fits {xs ys} (h : Together xs ys) (d f u) : Fit d f xs u ↔ Fit d f ys u := by
  have k : Perm (codes xs) (codes ys) := (h.1.map _).append (h.1.map _)
  simp only [Fit,h.2,←Many.distinct_iff,k.distinct,h.1.cash,h.1.mem]

end Dogma.Cession.Policy.Insurance.Batch
