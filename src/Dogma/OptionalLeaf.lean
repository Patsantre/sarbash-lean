import Dogma.GuaranteeDeskForm


set_option autoImplicit false
namespace Dogma.Guarantee.Call.Bundle.Revision
def set (b : Bool) (a : Annexure) : Annexure :=
  {a with conforms:=some (a.conforms.getD b)}
def fill (b : Bool) (xs : List Annexure) := xs.map (set b)

inductive Closed : List Annexure → List Annexure → Prop
  | nil : Closed [] []
  | cons (a : Annexure) (b : Bool) {xs ys} :
    Closed xs ys → Closed (a::xs) (set b a::ys)

theorem witness (b xs) : Closed xs (fill b xs) := by
  induction xs with
  | nil => exact .nil
  | cons a _ ih => exact .cons a b ih

inductive Weaker : List Annexure → List Annexure → Prop
  | nil : Weaker [] []
  | cons {a b : Annexure} {xs ys} :
    (∀ r : Need, appears a r=true → appears b r=true) → Weaker xs ys → Weaker (a::xs) (b::ys)

theorem bounds (xs ys) (h : Closed xs ys) : Weaker (fill false xs) ys ∧ Weaker ys (fill true xs) := by
  induction h with
  | nil => exact ⟨.nil,.nil⟩
  | cons a b _ ih =>
    constructor
    · apply Weaker.cons _ ih.1
      intro r
      cases e : a.conforms <;> cases b <;> simp [appears,set,e]
    · apply Weaker.cons _ ih.2
      intro r
      cases e : a.conforms <;> cases b <;> simp [appears,set,e]

theorem liftPick {r xs zs ys} (p : Pick r xs zs) (h : Weaker xs ys) :
    ∃ ts, Pick r ys ts ∧ Weaker zs ts := by
  induction p generalizing ys with
  | front e =>
    cases h with
    | cons a b => exact ⟨_,.front (a r e),b⟩
  | skip _ ih =>
    cases h with
    | cons a b =>
      obtain ⟨t,x,y⟩ := ih b
      exact ⟨_,.skip x,.cons a y⟩

theorem lift {rs xs ys} (p : Fits rs xs) (h : Weaker xs ys) : Fits rs ys := by
  induction p generalizing ys with
  | nil => exact .nil
  | cons e _ ih =>
    obtain ⟨_,a,b⟩ := liftPick e h
    exact .cons a (ih b)

def check (rs : List Need) (xs : List Annexure) : Option Bool :=
  if covers rs (fill false xs) then some true
  else if covers rs (fill true xs) then none else some false

theorem yes (rs xs) : check rs xs=some true ↔ ∀ ys, Closed xs ys → Fits rs ys := by
  constructor
  · intro h ys q
    have m : covers rs (fill false xs)=true := by
      cases a : covers rs (fill false xs) <;> cases b : covers rs (fill true xs) <;>
        simp_all [check]
    exact lift ((covers_iff ..).mp m) (bounds xs ys q).1
  · intro p
    have m := (covers_iff ..).mpr (p _ (witness false xs))
    simp [check,m]

theorem no (rs xs) : check rs xs=some false ↔ ∀ ys, Closed xs ys → ¬ Fits rs ys := by
  constructor
  · intro h ys q f
    have e := (covers_iff ..).mpr (lift f (bounds xs ys q).2)
    cases a : covers rs (fill false xs) <;> simp [check,a,e] at h
  · intro p
    have m := p _ (witness false xs)
    have n := p _ (witness true xs)
    simp [check,covers_iff,m,n]

theorem openOnly (rs xs) : check rs xs=none ↔
    (∃ ys, Closed xs ys ∧ Fits rs ys) ∧ ∃ ys, Closed xs ys ∧ ¬Fits rs ys := by
  constructor
  · intro h
    refine ⟨⟨_,witness true xs,?_⟩,⟨_,witness false xs,?_⟩⟩ <;>
      cases a : covers rs (fill false xs) <;> cases b : covers rs (fill true xs) <;>
      simp [check,←covers_iff,a,b] at h ⊢
  · rintro ⟨⟨u,e,a⟩,v,g,b⟩
    cases i : check rs xs with
    | none => rfl
    | some y =>
      cases y
      · exact False.elim (((no ..).mp i) u e a)
      · exact False.elim (b (((yes ..).mp i) v g))

theorem old (rs xs) (q : xs.all (fun (a : Annexure) => a.conforms.isSome)=true) :
    check rs xs=some (covers rs xs) := by
  have e (b) : fill b xs=xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.all_cons,Bool.and_eq_true] at q
      have z : set b a=a := by
        cases d : a.conforms <;> simp [set,d] at q ⊢
        rw [←d]
      change set b a :: fill b xs = a :: xs
      rw [z,ih q.2]
  cases w : covers rs xs <;> simp [check,e,w]
end Dogma.Guarantee.Call.Bundle.Revision
