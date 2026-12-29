import Dogma.ConditionalRelation
import Dogma.EventKeys
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Conditions.Relation.Cluster



structure Layout where
  target : Bond
  opening : List Bond
  revised : Nat
  deriving Repr, DecidableEq

def localRows (x : Layout) (d : Deal) := x.opening.filter fun b => b.deal==d
def others (x : Layout) (d : Deal) :=
  (localRows x d).filter fun b => b.key != x.target.key
def outside (x : Layout) (d : Deal) := x.opening.filter fun b => b.deal != d

theorem other_iff (x d b) :
    b ∈ others x d ↔ b ∈ x.opening ∧ b.deal=d ∧ b.key≠x.target.key := by
  simp [others,localRows,List.mem_filter,and_assoc]

def regular (b : Bond) := b.basis==.agreement && b.debtor != b.creditor && decide (0<b.units)
def related (p b : Bond) := regular b && b.source==p.source &&
  ((b.debtor==p.debtor && b.creditor==p.creditor) ||
   (b.debtor==p.creditor && b.creditor==p.debtor))

def Regular (b : Bond) := b.basis=.agreement ∧ b.debtor≠b.creditor ∧ 0<b.units
def Related (p b : Bond) := Regular b ∧ b.source=p.source ∧
  ((b.debtor=p.debtor ∧ b.creditor=p.creditor) ∨
   (b.debtor=p.creditor ∧ b.creditor=p.debtor))

theorem regular_iff (b) : regular b=true ↔ Regular b := by
  simp [regular,Regular,and_assoc]
theorem related_iff (p b) : related p b=true ↔ Related p b := by
  simp [related,Related,regular_iff,and_assoc]

def legal (x : Layout) (a : Term) :=
  let bs := localRows x a.deal
  regular x.target && x.target.deal==a.deal && bs.all (related x.target) &&
    EventKeys.distinct (bs.map Bond.key) &&
    (if a.changed=.create then decide (x.target.key ∉ bs.map Bond.key)
      else decide (x.target ∈ bs)) &&
    (addressed x.target a.content || bs.any fun b => addressed b a.content) &&
    a.changed != .duty &&
    (a.changed != .alter || (decide (0<x.revised) && x.revised != x.target.units))

def Valid (x : Layout) (a : Term) :=
  let bs := localRows x a.deal
  Regular x.target ∧ x.target.deal=a.deal ∧
    (∀ b ∈ bs, Related x.target b) ∧ EventKeys.Unique (bs.map Bond.key) ∧
    (if a.changed=.create then x.target.key ∉ bs.map Bond.key else x.target ∈ bs) ∧
    (Addressed x.target a.content ∨ ∃ b ∈ bs, Addressed b a.content) ∧
    a.changed≠.duty ∧ (a.changed=.alter → 0<x.revised ∧ x.revised≠x.target.units)

theorem legal_iff (x a) : legal x a=true ↔ Valid x a := by
  by_cases h : a.changed=.create <;> by_cases j : a.changed=.alter <;>
    simp [legal,Valid,h,j,regular_iff,related_iff,EventKeys.distinct_iff,
      List.all_eq_true,List.any_eq_true,addressed_iff,and_assoc]

theorem singleKey (xs : List Bond) (ok : EventKeys.Unique (xs.map Bond.key))
    {x y} (p : x ∈ xs) (q : y ∈ xs) (key : x.key=y.key) : x=y := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    rw [List.map_cons] at ok
    cases ok with
    | add fresh rest =>
      rcases List.mem_cons.mp p with a|i <;> rcases List.mem_cons.mp q with c|j
      · exact a.trans c.symm
      · subst x; exact False.elim (fresh (List.mem_map.mpr ⟨y,j,key.symm⟩))
      · subst y; exact False.elim (fresh (List.mem_map.mpr ⟨x,i,key⟩))
      exact ih rest i j

theorem described (x a) (h : Valid x a) (b) :
    b ∈ localRows x a.deal ↔
      (a.changed≠.create ∧ b=x.target) ∨ b ∈ others x a.deal := by
  obtain ⟨_,_,_,u,m,_⟩ := h
  rw [others,List.mem_filter,bne_iff_ne]
  constructor
  · intro i
    by_cases k : b.key=x.target.key
    · left
      split at m
      · exfalso; exact m (List.mem_map.mpr ⟨b,i,k⟩)
      rename_i d
      exact ⟨d,singleKey _ u i m k⟩
    exact .inr ⟨i,k⟩
  rintro (⟨d,rfl⟩|w)
  · simpa [d] using m
  exact w.1

theorem invoice (x a) (h : Valid x a) (p q n)
    (c : a.content=.invoice p q n) :
    ∃ b, (b=x.target ∨ b ∈ others x a.deal) ∧ b.deal=a.deal ∧
      b.creditor=p ∧ b.debtor=q ∧ b.key=n := by
  have g := h.2.2.2.2.2.1
  rw [c] at g
  rcases g with ⟨v,w,e⟩|⟨b,k,v,w,e⟩
  · exact ⟨_,.inl rfl,h.2.1,v.symm,w.symm,e.symm⟩
  obtain ⟨_,d⟩ := List.mem_filter.mp k
  exact ⟨b,((described _ _ h b).mp k).imp_left And.right,eq_of_beq d,v.symm,w.symm,e.symm⟩

def Ready (v : Source) (x : Layout) (a : Term) (w : Watch) :=
  Valid x a ∧ Window.Covered v a ∧ Reliable a w

theorem gate_iff (v x a w) :
    (legal x a && Window.allowed v a && checked a w)=true ↔ Ready v x a w := by
  simp [Ready, legal_iff, Window.allowed, Window.Covered, catalogue, checked_iff, and_assoc]

end Dogma.Conditions.Relation.Cluster
