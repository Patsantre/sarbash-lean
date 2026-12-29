import Dogma.GuaranteeInside
import Dogma.Distinct
import Obligations.GuaranteeAssignment



set_option autoImplicit false
namespace Dogma.Guarantee.Match

structure Link where
  origin : Person
  next : Person
  stamp : Moment
  deriving Repr, DecidableEq
structure Occurrence where
  id : Key
  edge : Link
  deriving Repr, DecidableEq


inductive Embeds : List Occurrence → List Occurrence → Prop
  | empty : Embeds [] []
  | skip {x xs ys} : Embeds xs ys → Embeds (x::xs) ys
  | take {x y : Occurrence} {xs ys} : x.edge=y.edge → Embeds xs ys → Embeds (x::xs) (y::ys)

def allocate : List Occurrence → List Occurrence → Bool
  | [],ys => ys.isEmpty
  | _::_,[] => true
  | x::xs,y::ys => allocate xs (y::ys) || (decide (x.edge=y.edge) && allocate xs ys)

theorem fits (xs ys) : allocate xs ys=true ↔ Embeds xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => .empty,fun _ => rfl⟩
    | cons y ys => exact ⟨(fun h => by cases h),(fun h => by cases h)⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨fun _ => .skip ((ih []).mp (by cases xs <;> rfl)),fun _ => rfl⟩
    | cons y ys =>
      simp only [allocate,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih]
      constructor
      · rintro (h|⟨m,h⟩)
        · exact .skip h
        · exact .take m h
      · intro h
        cases h with
        | skip h => exact .inl h
        | take m h => exact .inr ⟨m,h⟩

theorem bound {xs ys} (ok : Embeds xs ys) : ys.length ≤ xs.length := by
  induction ok with
  | empty => exact Nat.le_refl _
  | skip _ ih => exact Nat.le.step ih
  | take _ _ ih => exact Nat.succ_le_succ ih

def available (xs ys : List Occurrence) :=
  ys.all (fun y => xs.any (fun x => decide (x.edge=y.edge)))

theorem one {xs ys} (ok : Embeds xs ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, x.edge=y.edge := by
  induction ok with
  | empty => simp
  | skip _ ih =>
    intro y hy
    obtain ⟨z,h,e⟩ := ih y hy
    exact ⟨z,.tail _ h,e⟩
  | @take x y xs ys e _ ih =>
    intro z hz
    cases hz with
    | head => exact ⟨x,.head _,e⟩
    | tail _ h =>
      obtain ⟨w,hw,m⟩ := ih z h
      exact ⟨w,.tail _ hw,m⟩

def distinct (xs : List Occurrence) := Many.distinct (xs.map Occurrence.id)
def together (xs ys : List Occurrence) := distinct xs && distinct ys && allocate xs ys

theorem together_iff (xs ys) : together xs ys=true ↔
    Many.Distinct (xs.map Occurrence.id) ∧ Many.Distinct (ys.map Occurrence.id) ∧ Embeds xs ys := by
  simp only [together,distinct,Bool.and_eq_true,Many.distinct_iff,fits,and_assoc]

theorem individual (xs ys) (h : together xs ys=true) : available xs ys=true ∧ ys.length ≤ xs.length := by
  obtain ⟨_,_,k⟩ := (together_iff _ _).mp h
  exact ⟨by simpa [available,List.all_eq_true,List.any_eq_true] using one k,bound k⟩

def ab (i : Key) : Occurrence := ⟨i,⟨1,4,⟨14,2⟩⟩⟩
def ba (i : Key) : Occurrence := ⟨i,⟨4,1,⟨14,2⟩⟩⟩
def moves := [ab 1,ba 2,ab 3]
def deals := [ab 4,ba 5,ab 6]

theorem reuse :
    available (moves.take 2) deals=true ∧ together (moves.take 2) deals=false ∧
    together (moves.take 2) (deals.take 2)=true ∧ together moves deals=true ∧
    allocate [ab 1,ba 2,ab 1] deals=true ∧ together [ab 1,ba 2,ab 1] deals=false ∧
    available [ba 2,ab 1] [ab 4,ba 5]=true ∧ together [ba 2,ab 1] [ab 4,ba 5]=false ∧
    together [ab 1] [⟨4,⟨1,4,⟨14,1⟩⟩⟩]=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Match
