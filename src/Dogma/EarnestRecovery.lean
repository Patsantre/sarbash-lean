import Dogma.EarnestRight


set_option autoImplicit false
namespace Dogma.Earnest.Right
open Paper (Folder)

structure Wire where
  incident : Key
  payer : Person
  receiver : Person
  units : Nat
  received : Bool
  relevant : Bool
abbrev History := List (Item Wire)

def matchesAct (b : Incident) (y : Account) (t : Moment) (a : Item Wire) :=
  a.deal==b.contract && a.what.incident==b.id &&
  a.what.payer==y.cashFrom && a.what.receiver==y.cashTo &&
  a.what.received && a.what.relevant && b.established.earlier a.time && a.time.through t

theorem counted (b y t a) : matchesAct b y t a=true ↔
    a.deal=b.contract ∧ a.what.incident=b.id ∧
    a.what.payer=y.cashFrom ∧ a.what.receiver=y.cashTo ∧
    a.what.received=true ∧ a.what.relevant=true ∧ b.established.earlier a.time=true ∧
    a.time.through t=true := by
  simp [matchesAct,and_assoc]

def actual (b : Incident) (y : Account) (t : Moment) : History → Nat
  | [] => 0
  | e::es => (if matchesAct b y t e then e.what.units else 0)+actual b y t es

structure Sheet where
  right : Account
  collected : Nat
  left : Nat
  deriving Repr, DecidableEq

def due (y : Account) := y.components.principal+y.components.separate
def outcome (x : Folder) (b : Incident) (t d : Moment) (xs : History) : Option Sheet := do
  let y ← rights x b t d
  let seen := xs.filter (fun e => e.time.through t)
  let n := actual b y t seen
  if Trace.ordered seen && decide (n≤due y) then
    some ⟨y,n,due y-n⟩
  else none

theorem settled (x b t d xs z) : outcome x b t d xs=some z ↔
    Due x b t d z.right ∧
    let seen := xs.filter (fun e => e.time.through t)
    Trace.Admissible seen ∧ z.collected=actual b z.right t seen ∧
    z.collected+z.left=due z.right := by
  cases z with
  | mk y n u =>
    simp only [outcome,←bill]
    cases k : rights x b t d with
    | none => simp
    | some w =>
      by_cases g : w=y
      · subst w
        simp [Trace.ordered_iff]
        constructor
        · rintro ⟨⟨v,w⟩,i,l⟩; exact ⟨v,i.symm,by omega⟩
        · rintro ⟨v,i,l⟩; exact ⟨⟨v,by omega⟩,i.symm,by omega⟩
      · simp [g]

theorem remaining (x b t d xs z) (h : outcome x b t d xs=some z) :
    let n := amount x.sale x.payment t
    (z.right.obligor=x.payment.payer ∧ z.right.components.retained=n ∧
      z.collected=0 ∧ z.left=0) ∨
    (z.right.obligor=x.payment.recipient ∧ z.right.components.retained=0 ∧
      z.collected+z.left=2*n) := by
  obtain ⟨a,_,_,c⟩ := (settled ..).mp h
  obtain ⟨_,_,p,_⟩ := parties x b t d z.right ((bill ..).mpr a)
  simp only [due] at c
  rcases p with ⟨g,_,e⟩|⟨g,_,e⟩
  · left;rw [e] at c ⊢;simp [g];simp at c;omega
  · right;rw [e] at c ⊢;simp [g];simp at c;omega

end Dogma.Earnest.Right
