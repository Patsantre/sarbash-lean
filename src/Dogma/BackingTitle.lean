import Dogma.BackingAssent



set_option autoImplicit false
namespace Dogma.Backing.Assent.Thing

structure Clause where
  proposal : Offer
  asset : Key
  deriving Repr, DecidableEq
abbrev Vote := Item (Person × Clause)

def project (x : Vote) : Word := ⟨x.uid,x.deal,x.time,(x.what.1,x.what.2.proposal)⟩

def inTime (c : Clause) (v : Item Delivery) (x : Vote) :=
  x.what.2==c && x.deal==c.proposal.debt.deal && x.uid != v.uid && x.time.earlier v.time &&
  (x.what.1==c.proposal.giver || x.what.1==c.proposal.debt.creditor)

def coherent (c : Clause) (b : Bond) (xs : List Vote) (v : Item Delivery) (clear : Evidence) :=
  c.proposal.debt==b && c.proposal.giver==b.debtor && clear==.yes &&
  Trace.ordered xs && xs.all (inTime c v)

def interpret (c : Clause) (b : Bond) (xs : List Vote) (v : Item Delivery) (t : Moment)
    (clear : Evidence) (s : Status) :=
  if coherent c b xs v clear then
    title (terms c.proposal (xs.map project) t true) c.asset b.debtor b.creditor (some v) b t s
  else .outsider

def Effective (c : Clause) (b : Bond) (xs : List Vote) (v : Item Delivery) (t : Moment)
    (clear : Evidence) :=
  c.proposal.debt=b ∧ c.proposal.giver=b.debtor ∧ clear=.yes ∧
  Trace.Admissible xs ∧ (∀ x ∈ xs, inTime c v x=true) ∧
  (∃ x ∈ xs, x.what=(b.creditor,c)) ∧ (∃ x ∈ xs,x.what=(b.debtor,c)) ∧
  b.debtor≠b.creditor ∧ Qualifies {b with conduct:=.doAct,object:=.thing c.asset} v ∧
  v.time.through t=true ∧ v.what.units=1

theorem voters (c b xs v t p e) (ok : coherent c b xs v e=true)
    (u : v.time.through t=true) :
    spoke c.proposal (xs.map project) t p=true ↔ ∃ x ∈ xs,x.what=(p,c) := by
  simp only [coherent,Bool.and_eq_true,List.all_eq_true] at ok
  have a (x) (m : x ∈ xs) :
      x.what.2=c ∧ x.deal=c.proposal.debt.deal ∧ x.time.through t=true := by
    have z := ok.2 x m
    simp only [inTime,Bool.and_eq_true,beq_iff_eq,and_assoc] at z
    refine ⟨z.1,z.2.1,?_⟩
    have d := z.2.2.2.1
    simp only [Moment.before_iff,Moment.through_iff] at d u ⊢;omega
  simp only [spoke_iff,Said,List.mem_map]
  constructor
  · rintro ⟨_,⟨x,m,rfl⟩,_,_,j⟩
    exact ⟨x,m,Prod.ext (Prod.mk.inj j).1 (a x m).1⟩
  rintro ⟨x,m,y⟩
  exact ⟨project x,⟨x,m,rfl⟩,(a x m).2.1,(a x m).2.2,by simp [project,y]⟩

theorem retained (c b xs v t e s) :
    interpret c b xs v t e s=.retained ↔ Effective c b xs v t e ∧ s=.breached := by
  have ok : coherent c b xs v e=true ↔
      c.proposal.debt=b ∧ c.proposal.giver=b.debtor ∧ e=.yes ∧
      Trace.Admissible xs ∧ ∀ x ∈ xs, inTime c v x=true := by
    simp [coherent,Trace.ordered_iff,List.all_eq_true,and_assoc]
  unfold interpret
  split <;> rename_i g
  · rw [noLoss]
    obtain ⟨a,d,h,r,j⟩ := ok.mp g
    simp only [terms,Effective,a,d,h,r,j,Option.some.injEq,exists_eq_left',true_and]
    constructor
    · rintro ⟨l,w,i,⟨y,u,q⟩,z⟩
      exact ⟨⟨j,(voters _ _ _ _ _ _ _ g u).mp l,(voters _ _ _ _ _ _ _ g u).mp w,i,y,u,q⟩,z⟩
    rintro ⟨⟨_,l,w,i,y,u,q⟩,z⟩
    exact ⟨(voters _ _ _ _ _ _ _ g u).mpr l,(voters _ _ _ _ _ _ _ g u).mpr w,i,⟨y,u,q⟩,z⟩
  exact iff_of_false (by intro x;cases x) (fun h =>
    g (ok.mpr ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2.1,h.1.2.2.2.2.1⟩))

theorem restore (c b xs v t e) :
    interpret c b xs v t e .proper=.restore ↔ Effective c b xs v t e := by
  have same : interpret c b xs v t e .proper=.restore ↔
      interpret c b xs v t e .breached=.retained := by
    unfold interpret
    split
    · unfold title;dsimp;split <;> decide
    decide
  simp [same,retained]
end Dogma.Backing.Assent.Thing
