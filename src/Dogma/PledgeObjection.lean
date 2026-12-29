import Dogma.PledgeReprice
set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File
namespace Defense



def basis (w : From) (l : Lost.Reading) (i : Input) : Option Table :=
  match Damage.evaluate w l .atRefusal .continuous .whole (underlying i) with
  | .error _ => none
  | .ok rows => some rows

theorem priced (w l i rows) :
    basis w l i=some rows ↔ Active .continuous (underlying i) ∧
      readings w l (underlying i)=rows ∧ rows≠[] := by
  have e : basis w l i=some rows ↔
      Damage.evaluate w l .atRefusal .continuous .whole (underlying i)=.ok rows := by
    unfold basis
    cases Damage.evaluate w l .atRefusal .continuous .whole (underlying i) <;> simp
  rw [e,evaluated]
  have a : (underlying i).offer=none := rfl
  have b : underlying (underlying i)=underlying i := rfl
  simp [a,b]
  intro _
  constructor
  · rintro ⟨y,rfl⟩;exact ⟨rfl,y⟩
  · rintro ⟨rfl,z⟩;exact ⟨z,rfl⟩

def afterLoss (i : Input) (xs : Payments) :=
  i.old.maximum=i.file.payment.primary.b.units ∧ i.old.assigned=none ∧
  i.facts.event=.ended ∧
  (xs.prior++xs.later).all (fun x => i.facts.changed.earlier x.time &&
    x.time.earlier i.file.payment.move.date)=true
instance (i xs) : Decidable (afterLoss i xs) := by unfold afterLoss; infer_instance

inductive Outcome where
  | paid
  | released (why : Effect)
  | noRequest
  | needEvidence
  | quoted (rows : Table)
  | alternatives (two : Pair)
  deriving DecidableEq, Repr

def next (w : From) (l : Lost.Reading) (i : Input) (xs : Payments) (balance n : Nat) : Outcome :=
  match basis w l i with
  | none => .needEvidence
  | some rows =>
    if xs.prior=[] ∧ xs.later=[] ∧ n=Inheritance.cap i.file then .quoted rows
    else if afterLoss i xs then .alternatives (quotations i l balance n)
    else .needEvidence

def applyTo (w : From) (l : Lost.Reading) (i : Input) (xs : Payments) (x : View) :=
  if x.account.outstanding=0 then Outcome.paid
  else match x.why with
  | some e => .released e
  | none =>
    match x.beforeRefusal with
    | none => .noRequest
    | some u => next w l i xs x.account.outstanding u.qty

def assess (w : From) (l : Lost.Reading) (i : Input) (r : Route) (v : Timing) (s : Size) (xs : Payments) :=
  (see i r v s i.file.payment.move.date xs).map fun x => (x,applyTo w l i xs x)

theorem verified (w l i r v s xs z out) :
    assess w l i r v s xs=some (z,out) ↔
      see i r v s i.file.payment.move.date xs=some z ∧ applyTo w l i xs z=out := by
  cases h : see i r v s i.file.payment.move.date xs <;> simp [assess,h]
  <;> rintro rfl <;> rfl

theorem noRebilling (w l i r v s xs z out) (ok : assess w l i r v s xs=some (z,out)) :
    (out=.paid ↔ z.account.outstanding=0) ∧
    ∀ e, out=.released e ↔ z.why=some e := by
  obtain ⟨h,rfl⟩ := (verified ..).mp ok
  by_cases empty : z.account.outstanding=0
  · simp [applyTo,empty,(discharged _ _ _ _ _ _ _ h empty).1]
  cases j : z.why with
  | some e => simp [applyTo,j,empty]
  | none =>
    cases a : z.beforeRefusal with
    | none => simp [applyTo,j,empty,a]
    | some u =>
      by_cases f : xs.prior=[] ∧ xs.later=[] ∧ u.qty=Inheritance.cap i.file <;>
        by_cases g : afterLoss i xs <;> cases k : basis w l i <;>
        simp [applyTo,empty,j,a,next,k,f,g]

end Defense
end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
