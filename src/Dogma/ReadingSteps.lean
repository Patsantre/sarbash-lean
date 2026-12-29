import Dogma.ReadingPath
set_option autoImplicit false
namespace Dogma.Repeat.Pathway
open Revision Integrated Common



def Allowed (h : Common.History) (q : Plan) (p : Rights) (r : Step) : Prop :=
  match r.kind with
  | .choose a | .pay a => p.enables a=true ∧ ∀ c ∈ (h.pick q.election).toList, c=path a
  | .submit => p.regress=true ∧ (∀ c ∈ (h.pick q.election).toList, c=path .debtor) ∧
    h.e.act ≠ Evidence.no ∧ (paper h r).problem .checkBalance=none
  | .restore =>
    ∃ d k m u, Supported h q p d k m u ∧ r.sum≤u

theorem consistent (h : Common.History) (q : Plan) (a : Repeat.Route) :
    agrees h q a=true ↔ ∀ c ∈ (h.pick q.election).toList, c=path a := by
  cases e : h.pick q.election <;> simp [agrees,e]

theorem allowed_iff (h : Common.History) (q : Plan) (p : Rights) (r : Step) :
    authorized h q p r=true ↔ Allowed h q p r := by
  cases k : r.kind with
  | restore =>
    simp only [authorized,Allowed,k,← assess_iff]
    cases assess h q p <;> simp [and_assoc]
  | _ => simp [authorized,Allowed,k,consistent,FilingReview.Row.valid,and_assoc] <;>
      cases (paper h r).problem .checkBalance <;> simp

def Safe (h : Common.History) : Prop :=
  h.actual.paid ≤ h.e.claim.limit ∧ h.cash.fromCreditor+h.returned ≤ h.e.claim.limit

def CanMove (b : Opening) (t : Moment) (q : Plan) (p : Rights)
    (x : Book) (r : Step) (y : Book) : Prop :=
  Identified b t x r ∧ Allowed x.h q p r ∧ Safe y.h ∧
  assess y.h q p ≠ .incompatible ∧ y=next x r

theorem move_iff (b : Opening) (t : Moment) (q : Plan) (p : Rights)
    (x : Book) (r : Step) (y : Book) :
    move b t q p x r=.ok y ↔ CanMove b t q p x r y := by
  have cap (h : Common.History) : capped h=true ↔ Safe h := by simp [capped,Safe]
  constructor
  · intro h
    unfold move at h
    repeat' first | contradiction | split at h
    rename_i n a c good
    have id := (named_iff b t x r).mp (by simpa using n)
    have auth := (allowed_iff x.h q p r).mp (by simpa using a)
    have keep := (cap (next x r).h).mp (by simpa using c)
    cases h
    exact ⟨id,auth,keep,good,rfl⟩
  · rintro ⟨n,a,c,g,rfl⟩
    simp [move,(named_iff _ _ _ _).mpr n,(allowed_iff _ _ _ _).mpr a,(cap _).mpr c,g]

structure Stop where
  step : Step
  reason : Refusal
  beforeState : Book
  deriving Repr, DecidableEq

def execute (b : Opening) (t : Moment) (q : Plan) (p : Rights) (x : Book) :
    List Step → Except Stop Book
  | [] => .ok x
  | a::rs => match move b t q p x a with
    | .error f => .error ⟨a,f,x⟩
    | .ok y => execute b t q p y rs

inductive Fits (b : Opening) (t : Moment) (q : Plan) (p : Rights) :
    Book → List Step → Book → Prop
  | empty (x : Book) : Fits b t q p x [] x
  | more {x y z : Book} {r : Step} {rs : List Step} :
    CanMove b t q p x r y → Fits b t q p y rs z → Fits b t q p x (r::rs) z

theorem execute_iff (b : Opening) (t : Moment) (q : Plan) (p : Rights)
    (x : Book) (rs : List Step) (z : Book) :
    execute b t q p x rs=.ok z ↔ Fits b t q p x rs z := by
  induction rs generalizing x with
  | nil =>
    constructor
    · intro h
      cases (show Except.ok (ε:=Stop) x=Except.ok z from h)
      exact .empty _
    · intro h
      cases h
      rfl
  | cons a rs ih =>
    constructor
    · rw [execute]
      cases e : move b t q p x a with
      | error => intro h; contradiction
      | ok y => exact fun h => .more ((move_iff _ _ _ _ _ _ _).mp e) ((ih y).mp h)
    · intro h
      cases h with
      | more g f => rw [execute,(move_iff _ _ _ _ _ _ _).mpr g]; exact (ih _).mpr f



theorem divide (b : Opening) (t : Moment) (q : Plan) (p : Rights)
    (x : Book) (u v : List Step) (z : Book) :
    Fits b t q p x (u++v) z ↔ ∃ y, Fits b t q p x u y ∧ Fits b t q p y v z := by
  induction u generalizing x with
  | nil =>
    constructor
    · exact fun h => ⟨x,.empty _,h⟩
    · rintro ⟨_,g,h⟩; cases g; exact h
  | cons a u ih =>
    constructor
    · intro h
      cases h with
      | more g f =>
        obtain ⟨y,m,n⟩ := (ih _).mp f
        exact ⟨y,.more g m,n⟩
    · rintro ⟨y,h,n⟩
      cases h with
      | more g f => exact .more g ((ih _).mpr ⟨y,f,n⟩)

theorem atReturn {b : Opening} {t : Moment} {q : Plan} {p : Rights}
    {x z : Book} {u v : List Step} {r : Step}
    (run : Fits b t q p x (u++r::v) z) (act : r.kind=.restore) :
    ∃ y d k m left, Fits b t q p x u y ∧ Identified b t y r ∧
      Supported y.h q p d k m left ∧ r.sum≤left ∧ y.h.returned+r.sum≤m := by
  obtain ⟨y,m,n⟩ := (divide _ _ _ _ _ _ _ _).mp run
  cases n with
  | more f _ =>
    have h := f.2.1
    simp only [Allowed,act] at h
    obtain ⟨d,k,l,w,h,a⟩ := h
    have prior := h.2.2.2.2.2.2.2.2
    exact ⟨y,d,k,l,w,m,f.1,h,a,by omega⟩

end Dogma.Repeat.Pathway
