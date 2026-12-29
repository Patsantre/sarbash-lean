import Dogma.FaultTrials
set_option autoImplicit false
namespace Dogma.Redress.Fault.Intent
open Guarantee.Ceiling (Blame Reach Source)

def attitude : Option Degree → Evidence
  | none => .unknown
  | some .deliberate => .yes
  | some _ => .no



def establish (g : Option Degree) (e : Evidence) (closed : Bool) (_foresaw : Bool) : Option Blame :=
  match (attitude g).meet e with
  | .conflict => none
  | .yes => some .intent
  | .no => some .absence
  | .unknown => if closed then some .burden else some .unsettled

theorem conflict (g e c f) : establish g e c f=none ↔
    ¬∃ b, (attitude g).allows b=true ∧ e.allows b=true := by
  simp only [← Evidence.meet_iff]
  unfold establish
  cases (attitude g).meet e <;> cases c <;> decide
theorem unproved (g e c f) : establish g e c f=some .burden ↔
    g=none ∧ e=.unknown ∧ c=true := by
  cases g with
  | none => cases e <;> cases c <;> simp [establish,attitude,Evidence.meet]
  | some g => cases g <;> cases e <;> simp [establish,attitude,Evidence.meet]



def merged (a : File) (d : Finding) (t : Moment) : File :=
  let k := record a.close t
  {a with grade:=if (degree a k).isNone && visible d k==Evidence.yes
    then some (d.atTime,.deliberate) else a.grade}

def indications (a : File) (d : Finding) (k : Moment) :=
  (visible d k).meet (match care a.review k with
    | .yes => Evidence.no
    | .conflict => .conflict
    | _ => .unknown)

def assess (a : File) (d : Finding) (t : Moment) (foreseen : Bool) :=
  let k := record a.close t
  if resolve .business .text a t==Result.inconsistent ||
      resolve .business .text a t==Result.lawful || prematureFinding a.breach.event d
  then none else
  if resolve .business .text (merged a d t) t==Result.inconsistent then none else
    establish (degree a k) (indications a d k) (locked a.close t) foreseen

theorem valid (a d t f u) (h : assess a d t f=some u) :
    resolve .business .text a t≠.inconsistent ∧ resolve .business .text a t≠.lawful ∧
    prematureFinding a.breach.event d=false := by
  unfold assess at h
  split at h
  · contradiction
  · rename_i j
    simpa [not_or,and_assoc] using j
theorem risk (a d t) : assess a d t true=assess a d t false := rfl

def applies (v : Reach) (s : Source) (signed atTime : Moment) :=
  signed.earlier atTime && (s==Source.joint || v==Reach.broad)

def fixed (v : Reach) (s : Source) (signed atTime : Moment) (fault : Option Blame) (cap raw : Nat) :=
  match fault with
  | none => none
  | some u =>
    if signed.earlier atTime then Guarantee.Ceiling.award v s u (some cap) raw
    else some (min cap raw)

theorem status (v s x y u cap n) (less : cap<n) :
    fixed v s x y (some u) cap n=some cap ↔
      applies v s x y=false ∨ u=Blame.absence := by
  have ne := Nat.ne_of_gt less
  cases h : x.earlier y <;> cases v <;> cases s <;> cases u <;>
    simp [fixed,applies,h,Guarantee.Ceiling.award,Nat.not_le.mpr less,Nat.min_eq_left (Nat.le_of_lt less),ne]

theorem full (v s x y u cap n) (less : cap<n) :
    fixed v s x y (some u) cap n=some n ↔
      applies v s x y=true ∧ (u=.intent ∨ u=.burden) := by
  cases h : x.earlier y <;> cases v <;> cases s <;> cases u <;>
    simp [fixed,applies,h,Guarantee.Ceiling.award,Nat.not_le.mpr less,Nat.min_eq_left (Nat.le_of_lt less),Nat.ne_of_lt less]

theorem unresolved (v s x y u cap n) :
    fixed v s x y (some u) cap n=none ↔
    applies v s x y=true ∧ cap<n ∧ u=.unsettled := by
  cases h : x.earlier y <;> simp [fixed,applies,h,Guarantee.Ceiling.unresolved] <;>
    simp [and_comm,and_assoc,and_left_comm]

theorem literal (s v) (x y : Moment) (cap n) (p : x.earlier y=true) (u) :
    fixed v s x y (some u) cap n=Guarantee.Ceiling.award v s u (some cap) n := by
  simp [fixed,p]

open Trials
def history (g : Nat) :=
  {file false no no 6 with grade:=if g==0 then none else some (day 5,if g==1 then .deliberate else .simple)}
def report (g n c : Nat) :=
  let a := history g
  let f := assess a (if n==1 then ⟨day 5,.no⟩ else missing) (day 6) false
  let gross := ((charged (merged a (if n==1 then ⟨day 5,.no⟩ else missing) (day 6)) 6).map Bond.units).getD 0
  let r := fixed .literal .joint (day 1) (day 4) f c gross
  [match f with | none => 4 | some .intent => 1 | some .absence => 2 | _ => 3,
    r.getD 0,(!r.isSome).toNat]

theorem examples :
    report 1 1 30=[4,0,1] ∧ report 0 0 30=[3,90,0] ∧
    report 1 0 30=[1,90,0] ∧ report 2 0 30=[2,30,0] ∧
    report 1 0 0=[1,90,0] ∧ report 2 1 0=[2,0,0] ∧
    report 0 0 100=[3,90,0] ∧ report 2 1 100=[2,90,0] ∧
    assess (history 1) missing (day 4) true=some .unsettled ∧
    assess (history 1) missing (day 5) false=some .intent ∧
    fixed .literal .joint ⟨4,0⟩ ⟨4,1⟩ (some .intent) 10 120=some 120 ∧
    fixed .literal .joint ⟨4,2⟩ ⟨4,1⟩ (some .intent) 10 120=some 10 ∧
    fixed .literal .undertaking ⟨4,0⟩ ⟨4,1⟩ (some .intent) 10 120=some 10 ∧
    fixed .broad .undertaking ⟨4,0⟩ ⟨4,1⟩ (some .intent) 10 120=some 120 ∧
    fixed .broad .undertaking ⟨4,0⟩ ⟨4,1⟩ (some .unsettled) 10 120=none ∧
    fixed .broad .undertaking ⟨4,0⟩ ⟨4,1⟩ (some .unsettled) 120 120=some 120 := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Fault.Intent
