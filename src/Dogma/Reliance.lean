import Dogma.Cosurety
set_option autoImplicit false
namespace Dogma.Personal.Lost
open Obligations.Surety (Impairment Collateral)
inductive Event where | ended | releasedPart | lease | market
  deriving Repr, DecidableEq
structure Reading where
  causeForEnd : Bool
  citizenForDecline : Bool
  deriving Repr, DecidableEq
structure Link where
  b : Bond
  p : Person
  grantor : Person
  pledge : Key
  affectedPledge : Key
  securedDebt : Key
  owner : Person
  signed : Moment
  starts : Moment
  since : Moment
  changed : Moment

  relianceAsOf : Option Moment
  event : Event
  affectedByK : Bool
  citizen : Bool
  waived : Bool
  old : Collateral
  now : Collateral

def linked (x : Link) :=
  x.p != x.grantor && x.owner==x.grantor && x.pledge==x.affectedPledge && x.b.key==x.securedDebt &&
    distinct x.b.debtor x.b.creditor x.p && x.grantor != x.b.creditor &&
    x.signed.through x.starts && x.since.through x.starts && x.starts.earlier x.changed &&
    x.relianceAsOf==some x.signed
def live (v : Reading) (x : Link) :=
  match x.event with
  | .ended => !v.causeForEnd || x.affectedByK
  | .market => false
  | _ => x.affectedByK
def void (v : Reading) (x : Link) :=
  x.waived && x.citizen && x.event != .market && (decide (x.event=.ended) || v.citizenForDecline)
def right (v : Reading) (x : Link) :=
  linked x && live v x && (!x.waived || void v x)

def relief (v : Reading) (x : Link) (n : Nat) :=
  if right v x then x.old.recoverable n - x.now.recoverable n else 0

theorem ties (x : Link) :
    linked x=true ↔ x.p≠x.grantor ∧ x.owner=x.grantor ∧ x.pledge=x.affectedPledge ∧ x.b.key=x.securedDebt ∧
    distinct x.b.debtor x.b.creditor x.p=true ∧ x.grantor≠x.b.creditor ∧
    x.signed.through x.starts=true ∧ x.since.through x.starts=true ∧
    x.starts.earlier x.changed=true ∧ x.relianceAsOf=some x.signed := by
  simp [linked,and_assoc]

theorem priceOnly (v : Reading) (x : Link) (e : x.event=.market) (n : Nat) :
    void v x=false ∧ right v x=false ∧ relief v x n=0 := by
  simp [void,right,relief,live,e]

theorem safeguards (v : Reading) (x : Link) :
    right v x=true ↔ linked x=true ∧ x.event≠.market ∧
      (x.affectedByK=true ∨ (x.event=.ended ∧ v.causeForEnd=false)) ∧
      (x.waived=false ∨ (x.citizen=true ∧ (x.event=.ended ∨ v.citizenForDecline=true))) := by
  cases h : x.event <;> cases k : x.waived <;> cases c : x.affectedByK <;>
    simp [right,live,void,h,k,c,and_assoc]
theorem formula (v : Reading) (x : Link) (n t : Nat) (pos : 0<t) :
    relief v x n=t ↔ right v x=true ∧ x.now.recoverable n + t = x.old.recoverable n := by
  cases a : right v x <;> simp [relief,a] <;> omega
theorem once (v : Reading) (x : Link) (n paid : Nat) (h : paid ≤ x.now.recoverable n) :
    paid+relief v x n ≤ n := by
  simp only [relief,Collateral.recoverable] at *
  split <;> omega

def law : Reading := ⟨true,true⟩
def project (x : Link) : Impairment :=
  ⟨x.old,x.now,linked x,x.affectedByK,true,x.waived⟩
theorem baseline (x : Link) (n : Nat) (valid : x.event≠.market) :
    relief law x n = (project x).release x.citizen n := by
  cases h : x.event <;> cases wa : x.waived <;> cases c : x.citizen <;>
    simp [relief,right,law,live,void,h,c,wa,Impairment.release,project] at *

def alternatives (x : Link) (n : Nat) :=
  [Reading.mk true true,⟨true,false⟩,⟨false,true⟩,⟨false,false⟩].map fun v => relief v x n

theorem spectrum (x : Link) (n y : Nat) :
    y ∈ alternatives x n ↔ ∃ v, relief v x n=y := by
  constructor
  · intro h
    obtain ⟨v,_,r⟩ := List.mem_map.mp h
    exact ⟨v,r⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    apply List.mem_map.mpr
    exact ⟨⟨a,b⟩,by cases a <;> cases b <;> decide,rfl⟩

def lease : Link :=
  ⟨old.debt,2,4,17,17,7,4,⟨2,1⟩,⟨3,2⟩,⟨1,1⟩,⟨4,1⟩,some ⟨2,1⟩,
   .lease,true,false,false,⟨80,20⟩,⟨60,20⟩⟩
def ended : Link := {lease with event:=.ended,now:=⟨0,0⟩}
def tenant : Link := {lease with citizen:=true,waived:=true}
theorem trials :
    alternatives lease 100=[20,20,20,20] ∧ relief law {lease with event:=.releasedPart} 100=20 ∧
    relief law lease 45=5 ∧ relief law ended 100=60 ∧
    relief law {ended with affectedPledge:=19} 100=0 ∧ relief law {ended with securedDebt:=8} 100=0 ∧ relief law {ended with grantor:=2,owner:=2} 100=0 ∧
    relief law {lease with since:=⟨3,3⟩} 100=0 ∧
    relief law {lease with relianceAsOf:=some ⟨3,2⟩} 100=0 ∧
    relief law {lease with changed:=⟨3,1⟩} 100=0 ∧
    alternatives {ended with affectedByK:=false} 100=[0,0,60,60] ∧
    alternatives {lease with affectedByK:=false} 100=[0,0,0,0] ∧
    alternatives tenant 100=[20,0,20,0] ∧
    alternatives {tenant with citizen:=false} 100=[0,0,0,0] ∧
    alternatives {ended with waived:=true,citizen:=true} 100=[60,60,60,60] := by decide
end Dogma.Personal.Lost
