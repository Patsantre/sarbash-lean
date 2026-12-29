import Dogma.AmendmentKindTests



set_option autoImplicit false
namespace Dogma.Unilateral.AmendmentKind.Correspondence

abbrev Entry := Item Message × Effect

def allowed (v : View) (x : Case) (e : Item Message) (y : Effect) : Prop :=
  Exercised v {x with selected := e} ∧ Content {x with selected := e} y

def scan (attempt : Item Message → Option Effect) : List (Item Message) → List Entry
  | [] => []
  | e::es =>
    match attempt e with
    | none => scan attempt es
    | some y => (e,y)::scan attempt es

def choices (v : View) (x : Case) := scan (fun e => execute v {x with selected := e}) x.mailbox

theorem neutral (v x e) : choices v {x with selected := e} = choices v x := by rfl

theorem exact_scan (attempt es e y) :
    (e,y) ∈ scan attempt es ↔ e ∈ es ∧ attempt e = some y := by
  induction es with
  | nil => simp [scan]
  | cons m es ih =>
    cases h : attempt m with
    | none =>
      rw [scan,h]
      simp only [ih,List.mem_cons]
      constructor
      · exact fun ⟨a,b⟩ => ⟨Or.inr a,b⟩
      · rintro ⟨rfl|a,b⟩
        · rw [h] at b; cases b
        · exact ⟨a,b⟩
    | some z =>
      rw [scan,h]
      simp only [List.mem_cons,Prod.mk.injEq,ih]
      constructor
      · rintro (⟨rfl,rfl⟩ | ⟨a,b⟩)
        · exact ⟨Or.inl rfl,h⟩
        · exact ⟨Or.inr a,b⟩
      · rintro ⟨rfl|a,b⟩
        · exact Or.inl ⟨rfl,(Option.some.inj (b.symm.trans h))⟩
        · exact Or.inr ⟨a,b⟩

theorem choices_iff (v x e y) : (e,y) ∈ choices v x ↔ allowed v x e y := by
  rw [choices,exact_scan,execute_iff]
  change (_ ∧ allowed v x e y) ↔ _
  exact ⟨And.right,fun h => ⟨h.1.2.1.1,h⟩⟩

def competition (v : View) (x : Case) :=
  let a := choices v x
  a.any fun b => a.any fun c => b.1.uid != c.1.uid

theorem competition_iff (v x) :
    competition v x = true ↔
      ∃ e y d z, allowed v x e y ∧ allowed v x d z ∧ e.uid ≠ d.uid := by
  simp only [competition,List.any_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨⟨e,y⟩,u,⟨d,z⟩,w,n⟩
    exact ⟨e,y,d,z,(choices_iff ..).mp u,(choices_iff ..).mp w,n⟩
  · rintro ⟨e,y,d,z,u,w,n⟩
    exact ⟨(e,y),(choices_iff ..).mpr u,(d,z),(choices_iff ..).mpr w,n⟩

theorem same_number {v x e y d z} (a : allowed v x e y) (b : allowed v x d z)
    (n : e.uid = d.uid) : e = d ∧ y = z := by
  have h := (execute_iff ..).mpr a
  have t := uniqueMessage _ _ _ h d b.1.2.1.1 b.1.2.1.2 n.symm
  change d = e at t
  subst d
  exact ⟨rfl, Option.some.inj (h.symm.trans ((execute_iff ..).mpr b))⟩

def single (v : View) (x : Case) :=
  if competition v x then none else execute v x

theorem single_iff (v x y) :
    single v x = some y ↔ allowed v x x.selected y ∧
      ∀ d z, allowed v x d z → d = x.selected ∧ z = y := by
  have base : execute v x = some y ↔ allowed v x x.selected y := execute_iff ..
  unfold single
  split
  next h =>
    rw [competition_iff] at h
    obtain ⟨e,u,d,z,l,r,n⟩ := h
    constructor
    · intro j; cases j
    rintro ⟨_,g⟩
    exact False.elim (n (congrArg Item.uid ((g _ _ l).1.trans (g _ _ r).1.symm)))
  next h =>
    rw [competition_iff] at h
    rw [base]
    refine ⟨fun a => ⟨a,?_⟩,And.left⟩
    intro d z b
    apply same_number b a
    exact Classical.byContradiction fun n => h ⟨d,z,x.selected,y,b,a,n⟩

theorem empty_iff (v x) :
    choices v x = [] ↔ ∀ e y, ¬ allowed v x e y := by
  simp only [← choices_iff]
  cases choices v x with
  | nil => simp
  | cons a as =>
    obtain ⟨e,y⟩ := a
    exact ⟨by simp,fun h => False.elim (h e y (List.mem_cons_self _ _))⟩

namespace Cases
open Tests
def lower := {(offer 90).selected with uid := 91,time := ⟨5,3⟩}
def twin := {offer 110 with mailbox := [(offer 110).selected,lower]}
def opposite := {twin with selected := lower}
def invalid := {(offer 89).selected with uid := 91,time := ⟨5,3⟩}
def higherOnly := {offer 110 with mailbox := [(offer 110).selected,invalid]}

theorem two_requests :
    run twin = some (.revised (newRent 110)) ∧
    run opposite = some (.revised {newRent 90 with notice := 91}) ∧
    competition strict twin = true ∧
    single strict twin = none ∧ single strict opposite = none ∧
    single strict higherOnly = some (.revised (newRent 110)) ∧
    choices strict (atTime twin ⟨6,9⟩) = [] ∧
    single strict {two with selected := second} =
      some (.revised {newRent 110 with notice := 91}) := by
  repeat' first | apply And.intro | rfl
end Cases
end Dogma.Unilateral.AmendmentKind.Correspondence
