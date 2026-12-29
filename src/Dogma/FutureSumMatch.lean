import Dogma.FutureRemainder
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace Dogma.Cession.Prospect.Named.General.Sums

def chosen (w : Clause) (j : Book) (x : Sale) (seen : Moment) :=
  identity w.wording (sphere (showAs w j x) (catalog w j) w.choice)
    (showAs w j x) w.choice w.date seen

def FitsDescription (w : Clause) (j : Book) (x : Sale) (seen : Moment) :=
  Selected w.wording (sphere (showAs w j x) (catalog w j) w.choice)
    (showAs w j x) w.choice w.date seen

theorem beforeCut (w j x seen) :
    chosen w (earlierCash w j) x seen=.yes ↔ FitsDescription w (earlierCash w j) x seen :=
  identity_iff ..

def find (w : Clause) (j : Book) (x : Sale) (t seen : Moment) :=
  j.complete && compatible w x && w.date.through t &&
  (w.date==compared w x t) &&
  w.terms.seller==w.wording.seller && decide (x∈pool w j) &&
  Many.distinct ((pool w j).map pair) && Many.distinct ((stock j.claims t).map pair) &&
  posted w j t && chosen w (earlierCash w j) x seen==.yes &&
  identity w.wording (sphere (showAs w j x) (catalog w j) w.choice)
    (showAs w j x) w.choice w.date seen==.yes

def Found (w : Clause) (j : Book) (x : Sale) (t seen : Moment) :=
  j.complete=true ∧ compatible w x=true ∧ w.date.through t=true ∧
  w.date=compared w x t ∧
  w.terms.seller=w.wording.seller ∧ x∈pool w j ∧
  Many.Distinct ((pool w j).map pair) ∧ Many.Distinct ((stock j.claims t).map pair) ∧
  (Posted w j t ∧ FitsDescription w (earlierCash w j) x seen) ∧ Selected w.wording (sphere (showAs w j x) (catalog w j) w.choice)
    (showAs w j x) w.choice w.date seen

theorem find_iff (w j x t seen) : find w j x t seen=true ↔ Found w j x t seen := by
  simp only [find,Found,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Many.distinct_iff,
    posted_iff,beforeCut,identity_iff,and_assoc]


theorem onlyOne (w j x y t s u r) (single : w.choice≠.each)
    (p : Found w j x t s) (q : Found w j y u r) : x=y := by
  obtain ⟨_,_,_,_,_,i,ids,_,_,a⟩ := p
  obtain ⟨_,_,_,_,_,k,_,_,_,b⟩ := q
  have z (h : showAs w j x=showAs w j y) : x=y := by
    apply byPair ids i k
    simpa only [coordinates] using congrArg pair h
  cases v : w.choice <;> rw [v] at a b single
  · exact False.elim (single rfl)
  · apply z
    exact (oneName a).2.2 _ b.2.2.1 b.2.2.2.1
  · apply z
    have e := (reference _ _ _ _ _ _ _ _ a).1
    have d := (reference _ _ _ _ _ _ _ _ b).1
    exact uniqueRef a.2.1 ((series_iff ..).mpr ⟨a.2.2.1,a.2.2.2.1⟩)
      ((series_iff ..).mpr ⟨b.2.2.1,b.2.2.2.1⟩) (e.trans d.symm)

theorem payment (w j x t s) (p : Found w j x t s)
    (y) (i : y∈pool w j) (a) (m : a∈wires j y w.date) :
    a.uid≠w.terms.id ∧
    y.born.earlier a.time=true ∧ Qualifies y.right.b a := by
  obtain ⟨_,_,dt,_,_,_,_,ids,z,_⟩ := p
  obtain ⟨u,k⟩ := (stock_iff ..).mp (List.mem_filter.mp i).1
  obtain ⟨v,b,c⟩ := (related ..).mp m
  exact realWire _ _ _ z.1 ids y ((stock_iff ..).mpr ⟨u,
    by simp only [Moment.through_iff] at k dt ⊢;omega⟩)
    a ((related ..).mpr ⟨v,by simp only [Moment.through_iff] at b dt ⊢;omega,c⟩)

theorem quantity (w j x t s) (p : Found w j x t s)
    (n) (q : w.wording.quantity=some n) : n=(showAs w j x).right.b.units := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := p
  have u := h.2.2.2.1
  rcases u.2.2.2.2.2.2.2.2.1 with v|v
  · rw [q] at v
    contradiction
  exact Option.some.inj (q.symm.trans v)
end Dogma.Cession.Prospect.Named.General.Sums
