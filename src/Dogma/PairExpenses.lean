import Dogma.PlacedNotice
set_option autoImplicit false

namespace Dogma.Repeat

theorem betterDebtor (n k d : Nat) :
    collectible ⟨true,true⟩ n k d .creditor < collectible ⟨true,true⟩ n k d .debtor ↔
    k<n ∧ k<d := by change min n k < min n d ↔ _; omega

theorem betterCreditor (n k d : Nat) :
    collectible ⟨true,true⟩ n k d .debtor < collectible ⟨true,true⟩ n k d .creditor ↔
    d<n ∧ d<k := by change min n d < min n k ↔ _; omega

namespace Common.Pair
open Life Life.Ledger Mixed Revision Integrated



inductive Letter where
  | absent
  | posted (send : Time) (prompt : Bool)
  | arrived (send got : Time) (soon onTime : Bool)
  deriving DecidableEq, Repr

def Letter.sent : Letter → Step
  | .absent => .absent
  | .posted a p | .arrived a _ p _ => .made a (Evidence.ofOption (some p))

def Letter.delivered : Letter → Step
  | .arrived _ b _ p => .made b (Evidence.ofOption (some p))
  | _ => .absent

structure Cost where
  source : EventId
  avertible : Evidence
  noDemand : Bool
  deriving DecidableEq, Repr

inductive Unit where
  | each
  | together
  deriving DecidableEq, Repr

structure Case where
  discharge : EventId
  letter : Letter
  first : Cost
  second : Cost
  plan : Plan
  unit : Unit
  deriving DecidableEq, Repr

def attach (f : Case) (s : Cost) : Supplement :=
  ⟨f.discharge,s.source,f.letter.sent,f.letter.delivered,s.avertible,s.noDemand⟩

def accepts (u : Unit) (a b : Option Path) : Bool :=
  u == .each || a.isNone || b.isNone || a == b

theorem accepts_iff (u a b) :
    accepts u a b=true ↔ (u=.together → ∀ i j, a=some i → b=some j → i=j) := by
  cases u <;> cases a <;> cases b <;> simp [accepts]

def compatible (f : Case) (a b : History) (x y : Row) : Bool :=
  (x.result != .incompatible) && (y.result != .incompatible) &&
  (!x.facts.otherKnowledge || y.facts.otherKnowledge) &&
  accepts f.unit (a.pick f.plan.election) (b.pick f.plan.election)

def joined (f : Case) (a b : History) :=
  (rows a f.plan).bind fun x =>
    ((rows b f.plan).filter (compatible f a b x)).map (fun y => (x,y))



def Fits (f : Case) (a b : History) (x y : Row) : Prop :=
  (a.e.act ≠ .conflict ∧ Extends a.e.file x.facts ∧ MayClaim f.plan.notice x.facts x.rights ∧
    assess a f.plan x.rights=x.result) ∧
  (b.e.act ≠ .conflict ∧ Extends b.e.file y.facts ∧ MayClaim f.plan.notice y.facts y.rights ∧
    assess b f.plan y.rights=y.result) ∧
  x.result ≠ .incompatible ∧ y.result ≠ .incompatible ∧
  (x.facts.otherKnowledge=true → y.facts.otherKnowledge=true) ∧
  (f.unit=.together → ∀ i j, a.pick f.plan.election=some i → b.pick f.plan.election=some j → i=j)

theorem joined_iff (f a b x y) :
    (x,y) ∈ joined f a b ↔ Fits f a b x y := by
  have imp (i j : Bool) : ((!i) || j)=true ↔ (i=true → j=true) := by cases i <;> cases j <;> decide
  have left (h : History) (r : Row) : r ∈ rows h f.plan ↔
      h.e.act ≠ .conflict ∧ Extends h.e.file r.facts ∧ MayClaim f.plan.notice r.facts r.rights ∧
      assess h f.plan r.rights=r.result := rows_iff ..
  simp only [joined,Joint.collect,List.mem_map,List.mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨u,l,v,⟨r,h⟩,rfl,rfl⟩
    simp only [compatible,Bool.and_eq_true,bne_iff_ne,imp,accepts_iff,and_assoc] at h
    exact ⟨(left _ _).mp l,(left _ _).mp r,h⟩
  rintro ⟨l,r,h⟩
  refine ⟨_,(left _ _).mpr l,_,⟨(left _ _).mpr r,?_⟩,rfl,rfl⟩
  simpa only [compatible,Bool.and_eq_true,bne_iff_ne,imp,accepts_iff,and_assoc] using h

end Common.Pair
end Dogma.Repeat
