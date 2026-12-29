import Dogma.UnityPaper
set_option autoImplicit false
namespace Dogma.Unity.Register



structure Group where
  predecessors : List Person
  successor : Person
  deriving Repr, DecidableEq

def after (v : Group) (p : Person) :=
  if p ∈ v.predecessors then v.successor else p

theorem belongs (v p) :
    after v p=v.successor ↔ p ∈ v.predecessors ∨ p=v.successor := by
  by_cases h : p ∈ v.predecessors <;> simp [after,h]

theorem pair (v x y) (h : x≠y) :
    after v x=after v y ↔
    (x ∈ v.predecessors ∨ x=v.successor) ∧ (y ∈ v.predecessors ∨ y=v.successor) := by
  by_cases a : x ∈ v.predecessors <;> by_cases b : y ∈ v.predecessors <;>
    simp [after,a,b,h]
  · exact eq_comm
  · intro e f; exact h (e.trans f.symm)

structure Entry where
  group : Group
  day : Moment
  known : Moment
  registered : Bool
  deriving DecidableEq, Repr


inductive Action where | inconsistent | awaiting | noChange | applied (g : Group)
  deriving Repr, DecidableEq

def check (e : Entry) (cut seen : Moment) :=
  if !cut.through seen || !e.day.through e.known then Action.inconsistent
  else if !e.day.through cut then .noChange
  else if !e.known.through seen then .awaiting
  else if e.registered then .applied e.group else .noChange

theorem active (e c s g) :
    check e c s=.applied g ↔ c.through s=true ∧ e.day.through e.known=true ∧
      e.day.through c=true ∧ e.known.through s=true ∧ e.registered=true ∧ e.group=g := by
  cases a : c.through s <;> cases b : e.day.through e.known <;>
    cases d : e.day.through c <;> cases k : e.known.through s <;>
    cases v : e.registered <;> simp [check,a,b,d,k,v]

theorem incomplete (e c s) :
    check e c s=.awaiting ↔ c.through s=true ∧ e.day.through e.known=true ∧
      e.day.through c=true ∧ e.known.through s=false := by
  cases a : c.through s <;> cases b : e.day.through e.known <;>
    cases d : e.day.through c <;> cases k : e.known.through s <;>
    cases v : e.registered <;> simp [check,a,b,d,k,v]

def merged (g : Group) (b : Bond) :=
  {b with creditor:=after g b.creditor,debtor:=after g b.debtor}

theorem closes (g b l n) (h : b.debtor≠b.creditor) :
    rule (merged g b) l n=.gone ↔
      (b.debtor ∈ g.predecessors ∨ b.debtor=g.successor) ∧
      (b.creditor ∈ g.predecessors ∨ b.creditor=g.successor) ∧ l=false ∧ n=false := by
  rw [normal]; simp only [merged,pair g _ _ h,and_assoc]

structure Allocation where
  closed : Nat
  openSum : Nat
  count : Nat
  deriving Repr, DecidableEq

def add (x y : Allocation) : Allocation :=
  ⟨x.closed+y.closed,x.openSum+y.openSum,x.count+y.count⟩
def part (b : Bond) (v : Option Group) (l n : Bool) : Allocation :=
  let gone := v.any (fun g => rule (merged g b) l n == .gone)
  if gone then ⟨b.units,0,0⟩ else ⟨0,b.units,(decide (0<b.units)).toNat⟩

def pieces (s : Cession.Share) (v : Option Group) :=
  add (part s.prior.b v false false) (part s.acquired.b v false false)

theorem balanced (b v l n) :
    (part b v l n).closed+(part b v l n).openSum=b.units ∧
    ((part b v l n).count=0 ↔ (part b v l n).openSum=0) := by
  unfold part; dsimp; split <;> cases h : b.units <;> simp [h,Bool.toNat]

theorem conservation (r e t a s) (v : Option Group) (h : Cession.Change r e t a s) :
    (pieces s v).closed+(pieces s v).openSum=r.b.units ∧
      ((pieces s v).count=0 ↔ (pieces s v).openSum=0) := by
  have x := balanced s.prior.b v false false
  have y := balanced s.acquired.b v false false
  have k := (Cession.remains _ _ _ _ h.2.2.2.2.2.2.2.2 (Cession.ceiling r e.cause)).1
  simp only [pieces,add]
  omega

end Dogma.Unity.Register
