import Dogma.RankLedger
set_option autoImplicit false
namespace Dogma.Rank.Series




structure Report where
  ledger : State
  transferable : Nat
  feasible : Option Nat
  successor : Option Bond
  deriving Repr, DecidableEq

def showBook (c : Pact) (b : Book) : Report :=
  let s := state c b
  ⟨s,min s.seniorOpen s.toForward,completion s,
    if s.titleMoved=0 then none else some (resulting c s)⟩
def result (v : Measure) (c : Pact) (es : List Entry) (t : Moment) :=
  (read v c es t).map (showBook c)

theorem issued (v c es t z) : result v c es t=some z ↔
    live c=true ∧ Trace.Admissible ((visible es t).map Entry.cash) ∧
    ∃ b, Sequence v c zero (visible es t) b ∧ showBook c b=z := by
  simp only [result,Option.map_eq_some',read_iff,and_assoc]
  exact ⟨fun ⟨b,h,k,w,j⟩ => ⟨h,k,b,w,j⟩,fun ⟨h,k,b,w,j⟩ => ⟨b,h,k,w,j⟩⟩

theorem exactlyOnce (v c es t z) (h : result v c es t=some z) :
    let xs := visible es t
    z.ledger.juniorOpen+total Option.isNone xs=c.junior.units ∧
    z.ledger.titleMoved=total Option.isSome xs ∧
    z.ledger.seniorOpen+z.ledger.titleMoved=c.senior.units ∧
    z.transferable=min z.ledger.seniorOpen z.ledger.toForward ∧
    (∀ n, z.feasible=some n ↔ z.ledger.toForward+n=z.ledger.seniorOpen) ∧
    ∀ k, z.successor=some k → k.key=c.senior.key ∧ k.debtor=c.senior.debtor ∧
      k.creditor=c.junior.creditor ∧ k.units=total Option.isSome xs ∧ 0<k.units := by
  obtain ⟨b,j,rfl⟩ := Option.map_eq_some'.mp h
  obtain ⟨⟨_,m,_,u,w⟩,_⟩ := balance _ _ _ _ _ j
  refine ⟨m,w,u,rfl,completion_iff _,?_⟩
  dsimp only [showBook]
  intro k
  split
  · intro y;cases y
  · next nz =>
    intro y;cases y
    exact ⟨rfl,rfl,rfl,w,Nat.pos_of_ne_zero nz⟩

theorem accumulated (c es t z) (h : result .account c es t=some z) :
    z.ledger.toForward+z.ledger.titleMoved=c.terms.owed (total Option.isNone (visible es t)) := by
  obtain ⟨b,j,rfl⟩ := Option.map_eq_some'.mp h
  have x := (accurate _ _ _ _ _ j).2.2.2.2.2 rfl
  have m := (counted ((read_iff ..).mp j).2.2).1
  simp only [zero,Nat.zero_add] at m
  obtain ⟨⟨_,_,u,_,g⟩,_⟩ := balance _ _ _ _ _ j
  change (state c b).toForward+(state c b).titleMoved=_
  exact (by rw [g,u,x,m])

theorem achievable (c es t z) (h : result .account c es t=some z) (n : Nat) :
    z.feasible=some n ↔ c.terms.owed (total Option.isNone (visible es t))+n=c.senior.units := by
  obtain ⟨_,_,q,_,k,_⟩ := exactlyOnce _ _ _ _ _ h
  rw [k,←accumulated _ _ _ _ h]
  omega

def exposed (v : Measure) (c : Pact) (b : Book) (n : Nat) :=
  min (c.senior.units-b.reserved) (addDue v c.terms b.paid (min (c.junior.units-b.paid) n))

def blocks (v : Measure) (c : Pact) (es : List Entry) (t : Moment) (a : Pursuit) :=
  (read v c es t).map fun b =>
    a.initiator==c.junior.creditor && a.requestedFrom==c.junior.debtor &&
    a.underKey==c.junior.key && decide (0<exposed v c b a.keep)

theorem exhausted (v c es t b) (h : read v c es t=some b) (p : c.senior.units≤b.reserved)
    (a : Pursuit) : blocks v c es t a=some false := by
  simp [blocks,h,exposed,Nat.sub_eq_zero_of_le p]

theorem inactive (c) (no : c.senior.units=0) (x a v es t) :
    transferRequired c x=false ∧ forbidden c a=false ∧ result v c es t=none := by
  simp [transferRequired,forbidden,no,result,read,live]



theorem initial (v c t a) (h : live c=true) :
    blocks v c [] t a=some (forbidden c a) := by
  obtain ⟨p,_,_,j,s⟩ := (current ..).mp h
  have z : addDue v c.terms 0 (min c.junior.units a.keep) =
      c.terms.owed (min c.junior.units a.keep) := by
    cases v <;> cases c.terms <;> simp [addDue,Split.owed]
  have start : read v c [] t=some zero := by simp [read,visible,h,Trace.ordered,consume]
  rw [blocks,start]
  apply congrArg some
  apply Bool.eq_iff_iff.mpr
  have pos (n : Nat) : 0<min c.senior.units n ↔ 0<n := by omega
  simp [exposed,zero,action_iff,p,j,s,z,pos,and_assoc]

def tiny (n : Nat) := {pact with junior:=credit 8 30 n,terms:=.fraction 1 2}
theorem excessRequest :
    let a := {ask with keep:=2}
    forbidden (tiny 1) a=false ∧ blocks .payment (tiny 1) [] ⟨1,1⟩ a=some false ∧
    blocks .account (tiny 1) [] ⟨1,1⟩ a=some false ∧
    forbidden (tiny 2) a=true ∧ blocks .account (tiny 2) [] ⟨1,1⟩ a=some true := by
  intro a; repeat' first | apply And.intro | rfl

end Dogma.Rank.Series
