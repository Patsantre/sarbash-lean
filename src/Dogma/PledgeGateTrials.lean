import Dogma.PledgeGate
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 23000
namespace Dogma.Personal.Transfer.Collateral.Damage

theorem actualRefusal (w l v c s i r)
    (valid : collision i=false) (term : Active c i)
    (plan : readings w l (underlying i)≠[]) :
    evaluate w l v c s i=.error r ↔ refused i v s=some r := by
  have win := (window_iff ..).mpr term
  cases a : readings w l (underlying i) with
  | nil => contradiction
  | cons x xs => cases k : refused i v s <;> simp [evaluate,valid,win,a,k,List.isEmpty]

theorem ownLimit (i v s) :
    refused i v s=some .refusedLimit ↔
    ∃ o, i.offer=some o ∧ whole i v o=false ∧
      s=.alsoLiability ∧ limited i v o=true := by
  cases h : i.offer with
  | none => simp [refused,h]
  | some o => cases k : whole i v o <;> cases f : limited i v o <;> cases s <;>
      simp [refused,h,k,f]

namespace Trial
def active (i : Input) (days : Nat → Bool) :=
  let f := i.file
  let p := f.payment
  {i with file:={f with payment:={p with i:={p.i with activeOn:=days}}}}

def fourth (day : Nat) :=
  let f := all.file
  let p := f.payment
  let t : Moment := ⟨4,1⟩
  let pay := {p.paid with delivery:={p.paid.delivery with time:=t}}
  let plan := {p with move:={p.move with date:=t},paid:=pay}
  active {all with file:={f with cut:=t,payment:=plan},facts:={all.facts with changed:=⟨day,1⟩}} (fun k => k != 2)
def gap := active (lost 1 1 1 1 0) (fun k => k==2)

def result (i : Input) (s := Size.whole) (v := Timing.atRefusal) (c := Period.events) : Except Obstacle (List (Nat × Nat)) :=
  match evaluate .start Lost.law v c s i with
  | .error h => Except.error (α:=List (Nat × Nat)) h
  | .ok xs => .ok (xs.map fun x : ResultLine × ResultLine => (x.1.reduction,x.2.reduction))

theorem ages :
    result gap=.error (.inactive .start) ∧ alternatives gap=[] ∧
    result (fourth 2)=.error (.inactive .change) ∧ alternatives (fourth 2)=[] ∧
    result (fourth 3)=.ok [(1,1)] ∧
    result (fourth 3) .whole .atRefusal .continuous=.error (.inactive .interruption) ∧
    result (active (fourth 3) fun _ => true) .whole .atRefusal .continuous=.ok [(1,1)] ∧
    result (active all fun k => k==1)=.error (.inactive .call) ∧
    result (tiny 1)=.ok [(0,1)] ∧ result (tiny 0)=.ok [(0,1)] := by
  repeat' first | apply And.intro | rfl

def requestAt (n : Nat) (who := 2) (time := Moment.mk 2 0) (denied := Moment.mk 2 1)
    (personal := false) (proper := true) : Input :=
  {all with offer:=some ⟨⟨⟨90,11,time,⟨7,who,1,.money 1,n⟩⟩,proper,personal⟩,[⟨90,1,denied⟩]⟩}
def repeated := {all with offer:=some ⟨⟨⟨5,99,⟨8,9⟩,⟨7,99,1,.money 1,1⟩⟩,false,true⟩,[]⟩}

theorem deniedAmount :
    result repeated=.error .repeatedId ∧ refused repeated .atRefusal .alsoLiability=none ∧
    result (requestAt 5)=.ok [(1,1)] ∧
    result (requestAt 5) .alsoLiability=.error .refusedLimit ∧
    result (requestAt 4) .alsoLiability=.ok [(1,1)] ∧
    result (requestAt 6) .alsoLiability=.ok [(1,1)] ∧
    result (requestAt 10)=.error .refusedDebt ∧
    result (requestAt 10) .alsoLiability=.error .refusedDebt ∧
    result (requestAt 5 0) .alsoLiability=.ok [(1,1)] ∧
    result (requestAt 5 2 ⟨1,4⟩) .alsoLiability=.ok [(1,1)] ∧
    result (requestAt 5 2 ⟨2,0⟩ ⟨2,1⟩ true) .alsoLiability=.ok [(1,1)] ∧
    result (requestAt 5 2 ⟨2,0⟩ ⟨2,1⟩ false false) .alsoLiability=.ok [(1,1)] ∧
    result (requestAt 5 2 ⟨2,0⟩ ⟨2,2⟩) .alsoLiability=.ok [(1,1)] := by
  repeat' first | apply And.intro | rfl

theorem dates :
    result (prior ⟨1,2⟩)=.ok [(1,1)] ∧
    result (prior ⟨1,2⟩) .whole .allRefusals=.error .refusedDebt ∧
    result (prior ⟨1,4⟩)=.error .refusedDebt ∧
    result (prior ⟨1,4⟩) .whole .bothActs=.ok [(1,1)] ∧
    result (prior ⟨1,4⟩ 2)=.ok [(1,1)] ∧ result late=.error .noCalculation := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Personal.Transfer.Collateral.Damage
