import Dogma.TrancheRows
set_option autoImplicit false
namespace Dogma.Repeat.Slice
open Personal

structure Order where
  payment : Parts.Allocation
  offset : Parts.Allocation
  deriving Repr, DecidableEq

def advance (v : Order) (b : Parts.State) (r : Row) :=
  Parts.next (if r.cash then v.payment else v.offset) r.cash b r.paid

def run (v : Order) : List Row → Parts.State → Parts.State
  | [],z => z
  | r::rs,z => run v rs (advance v z r)

def portion (v : Order) : List Row → Parts.State → List Portion
  | [],_ => []
  | r::rs,z =>
    let y := advance v z r
    (z.secured-y.secured,r.source)::portion v rs y

theorem step (v : Order) (b : Parts.State) (r : Row) (h : b.secured≤b.debt) :
    let y := advance v b r
    y.secured≤y.debt ∧ y.secured≤b.secured ∧ b.secured-y.secured≤r.paid ∧
      y.debt=b.debt-r.paid ∧ y.cash=b.cash+(if r.cash then b.secured-y.secured else 0) := by
  cases q : r.cash <;> cases p : v.payment <;> cases t : v.offset <;>
    simp [advance,Parts.next,q,p,t] <;> omega

theorem running (v rs) (b : Parts.State) (h : b.secured≤b.debt) :
    let z := run v rs b
    z.secured≤z.debt ∧ z.debt=b.debt-(sum true rs+sum false rs) ∧
    ∃ a o, Split rs (portion v rs b) a o ∧ z.cash=b.cash+a ∧
      z.secured+a+o=b.secured := by
  induction rs generalizing b with
  | nil =>
    simp only [run,portion,sum,Nat.add_zero,Nat.sub_zero]
    exact ⟨h,trivial,0,0,.empty,by simp,by omega⟩
  | cons r rs ih =>
    obtain ⟨i,j,k⟩ := r
    obtain ⟨e,u,p,w,c⟩ := step v b ⟨i,j,k⟩ h
    obtain ⟨g,y,a,o,d,z,bal⟩ := ih _ e
    simp only [run,portion]
    refine ⟨g,?_,?_⟩
    · cases j <;> simp [sum] at * <;> omega
    · cases j
      · exact ⟨_,_,Split.net p d,by simp only [Bool.false_eq_true,if_false] at c;omega,by omega⟩
      · exact ⟨_,_,Split.cash p d,by simp only [if_true] at c;omega,by omega⟩

def start (c last : Nat) (rs : List Row) : Parts.State :=
  ⟨sum true rs+sum false rs+last,c,0⟩
def atFinal (v : Order) (c last : Nat) (rs : List Row) :=
  run v rs (start c last rs)

theorem ordered (v c last rs) (h : Valid (totals c last rs)) :
    let z := atFinal v c last rs
    z.debt=last ∧
    (Allocation c last rs (z.cash+z.secured) z.secured (portion v rs (start c last rs)) ↔
      0<z.secured) := by
  have init : (start c last rs).secured≤(start c last rs).debt := by
    simp only [Valid,totals] at h
    unfold start;dsimp;omega
  obtain ⟨q,e,a,o,u,w,b⟩ := running v rs _ init
  unfold atFinal
  simp only [start] at q e u w b ⊢
  refine ⟨by omega,?_⟩
  constructor
  · rintro ⟨_,_,_,k,_⟩;exact k
  · intro k
    exact ⟨a,o,u,k,by omega,by omega,by omega⟩

end Dogma.Repeat.Slice
