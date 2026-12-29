import Dogma.RecoveryCourt



set_option autoImplicit false
namespace Dogma.Redress.Release.Worth
open Exchange.Batch (Entries seen)

theorem applies (c ys t a v z) (h : z ∈ decideAll c ys t a v)
    (complete : c.facts.complete=.yes) :
    z.covered=true ↔ c.exception=.ordinary ∧ whole a v (paid c.facts ys t)=true := by
  obtain ⟨_,_,m,_⟩ := (result ..).mp h
  obtain ⟨_,ok,g,e⟩ := (version ..).mp m
  have p : ok=true := by rw [complete] at g;exact g
  rw [← e,p]
  cases c.exception <;> simp [rule]

theorem quotation (c ys t v z) (h : z ∈ decideAll c ys t .both v)
    (closed : c.facts.complete=.yes) :
    let x := paid c.facts ys t
    z.covered=true ↔ c.exception=.ordinary ∧ 0<x.fine+x.separateLoss ∧
      (v=.joined ∧ x.fine+x.separateLoss≤x.forFine+x.forLoss ∨
       v=.distinct ∧ x.fine≤x.forFine ∧ x.separateLoss≤x.forLoss) := by
  simp [applies _ _ _ _ _ _ h closed,whole,Release.paid]

theorem author (c ys t z) (h : z ∈ decideAll c ys t .economic .distinct)
    (closed : c.facts.complete=.yes) :
    let s := accounting c.facts (seen ys t)
    z.covered=true ↔ c.exception=.ordinary ∧ 0<shortage s ∧
      expected s≤position s (count c.facts ys t) false := by
  rw [applies _ _ _ _ _ _ h closed,economic_iff]
  simp only [restored,if_neg (by decide : Direction.distinct≠.joined),Nat.add_zero]
  exact Iff.rfl

theorem gain (c ys t z) (h : z ∈ decideAll c ys t .economic .distinct)
    (closed : c.facts.complete=.yes) (paidUp : z.covered=true)
    (better : c.facts.taking<c.facts.extra) :
    let s := accounting c.facts (seen ys t)
    expected s<position s (count c.facts ys t) true ∧ z.canAsk=false := by
  have u := ((author _ _ _ _ h closed).mp paidUp).2.2
  refine ⟨recovery _ _ ((restored ..).mp u) better,?_⟩
  have k := ((result ..).mp h).2.2.2.2
  rw [←Bool.not_eq_true,k];simp [paidUp]

theorem difference (c ys t z w)
    (i : z∈decideAll c ys t .economic .distinct)
    (j : w∈decideAll c ys t .both .distinct)
    (closed : c.facts.complete=.yes) :
    let x := paid c.facts ys t
    (z.covered=true ∧ w.covered=false) ↔
      c.exception=.ordinary ∧ 0<x.separateLoss ∧ x.separateLoss≤x.forLoss ∧ x.forFine<x.fine := by
  have q := quotation _ _ _ _ _ j closed
  dsimp only at q ⊢
  rw [←Bool.not_eq_true (b:=w.covered),applies _ _ _ _ _ _ i closed,
    economic_iff,q]
  simp only [if_neg (by decide : Direction.distinct≠.joined),Nat.add_zero]
  cases c.exception <;> simp <;> omega

theorem closedUnder (s t ys b) (h : verified s t ys=true) (q : s.buy=some b) :
    Sign.reason (opinion s b) s.reckoning=.yes ∧
    Received (second b) s.reckoning (seen ys t) b.deal.qty ∧
    (accounting s (seen ys t)).spent=b.deal.qty*b.deal.each ∧
    (accounting s (seen ys t)).benefit=b.value := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,u⟩ := (full ..).mp h
  obtain ⟨p,_,_,y,d,_⟩ := u b q
  exact ⟨p,y,by simp only [accounting,q];exact (received_iff ..).mpr d,by simp [accounting,q]⟩




def allocated (v : Direction) (x : Ledger) :=
  min x.separateLoss (x.forLoss+if v=.joined then x.forFine-x.fine else 0)

theorem charged (v x) :
    allocated v x+(account v x).2=x.separateLoss ∧
    allocated v x≤x.forLoss+(if v=.joined then x.forFine-x.fine else 0) := by
  cases v <;> simp [allocated,account] <;> omega

def credited (c : Case) (ys : Entries) (t : Moment) (v : Direction) :=
  allocated v (paid c.facts ys t)

theorem replenished (c ys t z v) (h : z ∈ decideAll c ys t .economic v)
    (closed : c.facts.complete=.yes) :
    z.covered=true ↔ c.exception=.ordinary ∧ 0<repair c.facts (seen ys t) ∧
      credited c ys t v=repair c.facts (seen ys t) := by
  rw [applies _ _ _ _ _ _ h closed,economic_iff]
  have q : (paid c.facts ys t).separateLoss=repair c.facts (seen ys t) := rfl
  unfold credited allocated
  rw [q]
  apply and_congr_right;intro _
  apply and_congr_right;intro _
  omega

structure Report where
  sums : Figures
  bill : Ledger
  gap : Nat
  left : Nat × Nat
  applied : Nat
  assembled : Bool
  ideal : Int
  actual : Int
  withItem : Int
  results : List Outcome
  deriving Repr,DecidableEq

def review (c : Case) (ys : Entries) (t : Moment) (a : Reading) (v : Direction) :=
  let s := c.facts
  let xs := seen ys t
  let f := accounting s xs
  let p := paid s ys t
  let all := decideAll c ys t a v
  if allowed c ys t && !all.isEmpty then
    some (Report.mk f p (shortage f) (account v p) (allocated v p) (made s xs)
      (expected f) (position f (allocated v p) false) (position f (allocated v p) true) all)
  else none

theorem report (c ys t a v r) : review c ys t a v=some r ↔
    Admitted c ys t ∧ (∃ z,z∈decideAll c ys t a v) ∧
    r=⟨accounting c.facts (seen ys t),paid c.facts ys t,
       repair c.facts (seen ys t),account v (paid c.facts ys t),credited c ys t v,made c.facts (seen ys t),
       expected (accounting c.facts (seen ys t)),
       position (accounting c.facts (seen ys t)) (credited c ys t v) false,
       position (accounting c.facts (seen ys t)) (credited c ys t v) true,decideAll c ys t a v⟩ := by
  have u (xs : List Outcome) : (!xs.isEmpty)=true ↔ ∃ z,z∈xs := by
    cases xs with
    | nil => simp [List.isEmpty]
    | cons x xs => exact iff_of_true rfl ⟨x,by simp⟩
  simp [review,u,admission,credited,repair,and_assoc,@eq_comm Report _ r]

end Dogma.Redress.Release.Worth
