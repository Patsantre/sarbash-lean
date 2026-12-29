import Dogma.AssumedSurety
import Obligations.StatutoryDebtAccount
set_option autoImplicit false
namespace Dogma.ByLaw

inductive Reason where | avoidDistortion | maintainRisk | mitigateRisk
  deriving Repr, DecidableEq
structure Order where
  deal : Deal
  agent : Person
  principal : Person
  insolvency : Evidence
  inHisInterest : Evidence
  follows : Evidence
  deriving Repr, DecidableEq

def transaction (b : Bond) := b.basis==.agreement || b.basis==.unilateral
theorem transaction_iff (b : Bond) : transaction b=true ↔
    b.basis=.agreement ∨ b.basis=.unilateral := by simp [transaction]

def covers (a : Order) (b : Bond) :=
  transaction b && b.deal == a.deal && (b.debtor == a.agent || b.creditor == a.agent)
def change (a : Order) (b : Bond) :=
  if b.debtor==a.agent then Cession.replace b .debtor a.principal
  else Cession.replace b .creditor a.principal
inductive Outcome where | kept | shifted | needFacts | contradiction
  deriving Repr, DecidableEq

private def qualifiedEffect (a : Order) (b : Bond) (_r : Reason) : Outcome :=
  if !covers a b then .kept else
  let es := [a.insolvency,a.inHisInterest,a.follows]
  if decide (Evidence.conflict ∈ es) then .contradiction
  else if decide (Evidence.no ∈ es) then .kept
  else if decide (Evidence.unknown ∈ es) then .needFacts else .shifted

def separate (a : Order) (b : Bond) :=
  a.agent != a.principal && b.debtor != b.creditor &&
    a.principal != b.debtor && a.principal != b.creditor
def Separate (a : Order) (b : Bond) :=
  a.agent≠a.principal ∧ b.debtor≠b.creditor ∧ a.principal≠b.debtor ∧ a.principal≠b.creditor

theorem separate_iff (a b) : separate a b=true ↔ Separate a b := by
  simp [separate,Separate,and_assoc]

def effect (a : Order) (b : Bond) (r : Reason) :=
  if !covers a b then Outcome.kept
  else if a.agent == a.principal || b.debtor == b.creditor then .contradiction
  else if !separate a b then .needFacts
  else qualifiedEffect a b r

theorem reason (a : Order) (b : Bond) (r s : Reason) : effect a b r = effect a b s := rfl

private theorem qualified_iff (a : Order) (b : Bond) (r : Reason) :
    qualifiedEffect a b r=.shifted ↔ transaction b=true ∧ b.deal=a.deal ∧ (b.debtor=a.agent ∨ b.creditor=a.agent) ∧
      a.insolvency=.yes ∧ a.inHisInterest=.yes ∧ a.follows=.yes := by
  have link : covers a b=true ↔ transaction b=true ∧ b.deal=a.deal ∧
      (b.debtor=a.agent ∨ b.creditor=a.agent) := by simp [covers,and_assoc]
  cases h : covers a b
  · have no := mt link.mpr (by simp [h])
    constructor
    · simp [qualifiedEffect,h]
    · exact fun k => (no ⟨k.1,k.2.1,k.2.2.1⟩).elim
  · obtain ⟨l,d,p⟩ := link.mp h
    cases e : a.insolvency <;> cases i : a.inHisInterest <;> cases f : a.follows <;>
      simp [qualifiedEffect,h,e,i,f,l,d,p]

theorem shifted_iff (a : Order) (b : Bond) (r : Reason) :
    effect a b r=.shifted ↔ Separate a b ∧ transaction b=true ∧ b.deal=a.deal ∧
      (b.debtor=a.agent ∨ b.creditor=a.agent) ∧
      a.insolvency=.yes ∧ a.inHisInterest=.yes ∧ a.follows=.yes := by
  rw [← qualified_iff a b r,← separate_iff]
  cases p : covers a b
  · simp [effect,qualifiedEffect,p]
  cases h : separate a b
  · simp [effect,p,h]
    split <;> simp
  obtain ⟨x,y,_⟩ := (separate_iff ..).mp h
  simp [effect,p,h,x,y]

theorem different (a b r) (h : effect a b r=.shifted) :
    a.agent≠a.principal ∧ (change a b).creditor≠(change a b).debtor ∧ change a b≠b := by
  obtain ⟨⟨x,_,d,c⟩,_,_,part,_⟩ := (shifted_iff ..).mp h
  refine ⟨x,?_⟩
  by_cases p : b.debtor=a.agent
  · refine ⟨?_,?_⟩
    · simpa [change,p,Cession.replace] using Ne.symm c
    · intro k
      exact x (by simpa [change,p,Cession.replace] using (congrArg Bond.debtor k).symm)
  · have q := part.resolve_left p
    refine ⟨?_,?_⟩
    · simpa [change,p,Cession.replace] using d
    · intro k
      exact x (by simpa [change,p,q,Cession.replace] using (congrArg Bond.creditor k).symm)

def applyTo (a : Order) (b : Bond) (r : Reason) : Option Bond :=
  match effect a b r with | .shifted => some (change a b) | .kept => some b | _ => none

theorem both (a : Order) (p w : Bond) (r : Reason)
    (right : Separate a p) (dutyOK : Separate a w)
    (title : p.creditor=a.agent) (duty : w.debtor=a.agent) (other : p.debtor≠a.agent)
    (price : p.deal=a.deal) (work : w.deal=a.deal)
    (op : transaction p=true) (ow : transaction w=true)
    (ok : a.insolvency=.yes ∧ a.inHisInterest=.yes ∧ a.follows=.yes) :
    applyTo a p r = some (Cession.replace p .creditor a.principal) ∧
    applyTo a w r = some (Cession.replace w .debtor a.principal) := by
  have x := (shifted_iff a p r).mpr ⟨right,op,price,Or.inr title,ok⟩
  have y := (shifted_iff a w r).mpr ⟨dutyOK,ow,work,Or.inl duty,ok⟩
  simp [applyTo,x,y,change,other,duty]

theorem replacement_iff (a b r) :
    (∃ z, applyTo a b r=some z ∧ z≠b) ↔ Separate a b ∧ transaction b=true ∧ b.deal=a.deal ∧
      (b.debtor=a.agent ∨ b.creditor=a.agent) ∧
      a.insolvency=.yes ∧ a.inHisInterest=.yes ∧ a.follows=.yes := by
  rw [←shifted_iff a b r]
  cases h : effect a b r <;> simp [applyTo,h]
  exact (different _ _ _ h).2.2

theorem both_iff (a : Order) (p w : Bond) (r : Reason)
    (right : Separate a p) (dutyOK : Separate a w)
    (title : p.creditor=a.agent) (duty : w.debtor=a.agent)
    (price : p.deal=a.deal) (work : w.deal=a.deal)
    (op : transaction p=true) (ow : transaction w=true) :
    (applyTo a p r = some (Cession.replace p .creditor a.principal) ∧
     applyTo a w r = some (Cession.replace w .debtor a.principal)) ↔
      a.insolvency=.yes ∧ a.inHisInterest=.yes ∧ a.follows=.yes := by
  have other : p.debtor≠a.agent := title ▸ right.2.1
  constructor
  · intro h
    have ne : Cession.replace p .creditor a.principal ≠ p := by
      intro k
      exact right.2.2.2 (congrArg Bond.creditor k)
    exact ((replacement_iff a p r).mp ⟨_,h.1,ne⟩).2.2.2.2
  · exact both a p w r right dutyOK title duty other price work op ow

theorem another (a : Order) (b : Bond) (r : Reason) (h : b.deal ≠ a.deal) :
    applyTo a b r=some b := by simp [applyTo,effect,covers,h]

open Obligations.StatutoryDebt
theorem default (c : Case Key Person Nat) (votes : List (Assent Key Person)) (cut a : Assumption.Defence.Time)
    (ordinary : c.consent=.ordinary) :
    ({c with assents:=votes}).atTime cut a = c.atTime cut a :=
  Case.ordinaryIgnoresAssents c ordinary votes cut a

def amount (cap left used : Nat) := (Holder.mk 7 (.estate (some cap))).amount left used
theorem limited (cap left used k : Nat) :
    amount cap left used = .ok k ↔
      used ≤ cap ∧ k ≤ left ∧ k + used ≤ cap ∧ (k=left ∨ k + used=cap) := by
  simp only [amount,Holder.amount,Obligations.Surety.Heir.available]
  split <;> simp <;> omega

def consistent (cap balance used award : Nat) :=
  decide (used ≤ cap ∧ min balance (cap-used)=award)
theorem simultaneous (cap a b x y u v : Nat) :
    (consistent cap a u x && consistent cap b v y && decide (u ≤ v))=true ↔
      u ≤ v ∧ amount cap a u=.ok x ∧ amount cap b v=.ok y := by
  simp [consistent,Bool.and_eq_true,limited]; omega

theorem noRevival (cap a b x y u v : Nat) (smaller : b ≤ a)
    (ok : u ≤ v ∧ amount cap a u=.ok x ∧ amount cap b v=.ok y) : y ≤ x := by
  rw [limited,limited] at ok
  omega
end Dogma.ByLaw
