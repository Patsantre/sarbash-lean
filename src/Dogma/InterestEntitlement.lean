import Dogma.InterestDamage





set_option autoImplicit false
namespace Dogma.Overdue.Period.Damage.Entitlement
inductive Ground where
  | sameDay
  | independent (basis : Evidence)
  deriving Repr, DecidableEq
structure Finding where
  proof : Proof
  key : Key
  date : Moment
  reason : Ground
  deriving Repr, DecidableEq

def applies (c : Case) (p : Proof) (e : Finding) :=
  proved c p && e.proof==p && p.known.through e.date && e.date.through c.asOf &&
    e.key != p.loss.id && e.key != p.finding && e.key != c.fact.evidence.uid &&
    e.key != p.origin.key && p.loss.id != p.finding && p.loss.id != c.fact.evidence.uid &&
    c.book.payments.all (fun a => a.uid != e.key)

def basis (u : Nat → Evidence) (e : Finding) :=
  match e.reason with
  | .sameDay => u e.proof.loss.atTime.day
  | .independent b => b
def full (c : Case) (p : Proof) := Redress.newDuty (event c) p.loss
def receipt (c : Case) (p : Proof) := c.book.payments.filter fun e => p.loss.atTime.through e.time
def received (c p) := volume (full c p) c.asOf (receipt c p)

inductive Verdict where
  | unsupported
  | inconsistent
  | unresolved
  | denied
  | allowed (supplement : Nat) (paid : Nat) (remaining : Nat)
  deriving Repr, DecidableEq
def remainder (c p) (i : Nat) :=
  let n := p.loss.units-i
  let k := received c p
  Verdict.allowed n (min k n) (n-k)

def rule (c : Case) (u : Nat → Evidence) (p : Proof) (e : Finding) (i : Nat) :=
  if applies c p e then
    match basis u e with
    | .yes => remainder c p i
    | .no => .denied
    | .unknown => .unresolved
    | .conflict => .inconsistent
  else .unsupported
def review (c u f y w p e) :=
  (bill .quotation c u f y w).map fun i => (i,rule c u p e i)

theorem exact (c u f y w p e i n a x) :
    review c u f y w p e=some (i,.allowed n a x) ↔
      bill .quotation c u f y w=some i ∧ applies c p e=true ∧ basis u e=.yes ∧
        n=p.loss.units-i ∧ ∃ k, Received (full c p) c.asOf (receipt c p) k ∧ a=min k n ∧ x=n-k := by
  simp only [review,Option.map_eq_some',Prod.mk.injEq,← received_iff]
  cases t : applies c p e <;> cases h : basis u e <;>
    simp [rule,t,h,remainder,received,and_assoc]
  constructor
  · rintro ⟨_,j,rfl,rfl,rfl,rfl⟩
    exact ⟨j,rfl,rfl,rfl⟩
  rintro ⟨j,rfl,rfl,rfl⟩
  exact ⟨_,j,rfl,rfl,rfl,rfl⟩

theorem newRight (c u f y w p e i n a x)
    (h : review c u f y w p e=some (i,.allowed n a x)) :
    Redress.consequence (event c) c.asOf p.loss (basis u e==Evidence.yes)=some (full c p) ∧
    (full c p).source=c.book.reason.debt.key ∧ (full c p).creditor=c.book.reason.debt.creditor ∧
    (full c p).debtor=c.book.reason.debt.debtor ∧ i+a+x=max i p.loss.units ∧
    (0<x ↔ i+received c p<p.loss.units) := by
  obtain ⟨_,v,b,rfl,k,j,rfl,rfl⟩ := (exact ..).mp h
  have ok : proved c p=true := by
    simp only [applies,Bool.and_eq_true,and_assoc] at v
    exact v.1
  obtain ⟨d,_,_,_,neq,_,_,_,m⟩ := (necessary ..).mp ok
  rw [d] at neq
  have eq : received c p=k := (received_iff ..).mpr j
  exact ⟨(Redress.cause ..).mpr ⟨m,by simp [b],neq,rfl⟩,rfl,rfl,rfl,by omega,by omega⟩

theorem noGround (c u f y w p e i) :
    review c u f y w p e=some (i,.denied) ↔
      bill .quotation c u f y w=some i ∧ applies c p e=true ∧ basis u e=.no := by
  cases t : applies c p e <;> cases h : basis u e <;>
    simp [review,Option.map_eq_some',rule,t,h,remainder]
end Dogma.Overdue.Period.Damage.Entitlement
