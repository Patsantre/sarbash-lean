import Dogma.ReserveSchedule
import Dogma.InterestTitle
set_option autoImplicit false
namespace Dogma.Reserve
open Interest (title liable kept)

def paymentTitle (term : Interest.Term) :=
  title .citation {kept with contract:=term}

theorem onlyContract (term) : liable (paymentTitle term)=true ↔ term=.includeFee := by
  cases term <;> decide

inductive Rationale where | paidUse | negotiated | broadExclusion deriving DecidableEq, Repr



def useFee (r : Rationale) (term : Interest.Term) (began horizon event t : Nat) :=
  if term=Interest.Term.unknown then none
  else if (r=.paidUse ∧ term=.silent) ∨ liable (paymentTitle term)=true then
    some (min t (min horizon event)-began)
  else some 0

theorem alternative (r c b h e t n) (pos : 0<n) :
    useFee r c b h e t=some n ↔
    ((r=.paidUse ∧ c=.silent) ∨ c=.includeFee) ∧ min t (min h e)-b=n := by
  cases c <;> cases r <;> simp [useFee,onlyContract,Ne.symm (Nat.ne_of_gt pos)]



def late (r : Rationale) (outstanding : Nat) (wrongful penalty exception : Bool) :=
  r != Rationale.broadExclusion && decide (0<outstanding) && wrongful && (!penalty || exception)
theorem late_iff (r n w p x) :
    late r n w p x=true ↔ r≠.broadExclusion ∧ 0<n ∧ w=true ∧ (p=false ∨ x=true) := by
  simp [late,Bool.and_eq_true,and_assoc]

def paymentForUse (t clause paid : Nat) := do
  let n ← useFee .negotiated (if clause=1 then .includeFee else .silent) 1 3 3 t
  let p := if 2≤t then paid else 0
  return [n,p,n-p,p-n]
theorem periods :
    useFee .paidUse .silent 1 5 3 8=some 2 ∧ useFee .paidUse .silent 1 3 5 8=some 2 ∧
    useFee .negotiated .silent 1 5 3 8=some 0 ∧
    useFee .negotiated .unknown 1 5 3 8=none ∧
    late .negotiated 20 true false false=true ∧ late .negotiated 0 true false false=false ∧
    late .negotiated 20 true true false=false ∧ late .broadExclusion 20 true false false=false ∧
    paymentForUse 1 1 1=some [0,0,0,0] ∧ paymentForUse 2 1 1=some [1,1,0,0] ∧
    paymentForUse 3 1 1=some [2,1,1,0] ∧ paymentForUse 3 0 1=some [0,1,0,1] := by
  repeat' first | apply And.intro | rfl

inductive Transferable (i : Thing) : Prop where
  | shares : ∀ n, i=.shares n → Transferable i
  | bonds : ∀ n, i=.bonds n → Transferable i
  | other : ∀ n, i=.otherSecurity n → Transferable i
  | goods : ∀ n, i=.goods n → Transferable i

theorem identified (i) : eligible i .delivery=true ↔ Transferable i := by
  constructor
  · cases i with
    | money n | individual n => intro h; contradiction
    | shares n => intro _; exact .shares n rfl
    | bonds n => intro _; exact .bonds n rfl
    | otherSecurity n => intro _; exact .other n rfl
    | goods n => intro _; exact .goods n rfl
  · intro h
    cases h with
    | shares n e | bonds n e | other n e | goods n e => subst i; rfl

theorem delivery (s : Pact) (x : Claim) (d : x.basis=.delivery) :
    matchClaim s x=true ↔ x.id=s.debt ∧ x.debtor=s.giver ∧
      x.creditor=s.holder ∧ x.asset=s.asset ∧ Transferable x.asset := by
  simp [matchClaim,d,Bool.and_eq_true,and_assoc,identified]

namespace Tests
def substituted (a b : Thing) (deliver : Bool) :=
  {base with pact:={pact with asset:=a},funding:={payment with asset:=a},due:={base.due with asset:=b,basis:=if deliver then .delivery else .loss}}
def inspect (a b : Thing) (deliver : Bool) :=
  match answer (substituted a b deliver) 4 with
  | some [_,u,o,k] => [1,u,k,o]
  | _ => [0,0,0,0]
def paper (asset n : Nat) : Thing :=
  if asset=1 then .shares n else if asset=2 then .bonds n else .individual n

theorem whyClosed :
    let x := substituted (.bonds 1) (.bonds 2) true
    settle .automatic .independent x ⟨4,0⟩ closeTime .none = some ⟨0,0,0,10,true⟩ ∧
    settle .automatic .independent x ⟨4,0⟩ none .none = some ⟨0,0,10,0,false⟩ ∧
    settle .automatic .independent x ⟨20,0⟩ none .none = some ⟨0,0,10,0,false⟩ := by
  repeat' first | apply And.intro | rfl

theorem issue :
    inspect (.bonds 1) (.bonds 1) true=[1,8,2,0] ∧
    inspect (.bonds 1) (.bonds 2) true=[1,0,10,8] ∧
    inspect (.shares 1) (.bonds 1) true=[1,0,10,8] ∧
    inspect (.otherSecurity 1) (.otherSecurity 1) true=[1,8,2,0] ∧
    inspect (.goods 1) (.goods 1) true=[1,8,2,0] ∧
    inspect (.goods 1) (.goods 1) false=[1,0,10,8] ∧
    inspect (.individual 1) (.individual 1) true=[0,0,0,0] ∧
    draw .automatic .independent {(substituted (.bonds 1) (.bonds 1) true) with
      due:=⟨4,2,3,.bonds 1,10,.delivery⟩} t=10 := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Reserve
