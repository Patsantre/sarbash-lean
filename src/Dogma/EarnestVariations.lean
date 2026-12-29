import Dogma.EarnestRight


set_option autoImplicit false
namespace Dogma.Earnest.Right.Clause
open Paper (Folder ruling)
inductive Style where | cumulative | half deriving DecidableEq
inductive Base where | original | reduced | openQuestion deriving DecidableEq
structure Pact where
  contract : Key
  payer : Person
  receiver : Person
  agreed : Bool
  style : Style
  made : Moment

def matchesSale (x : Folder) (p : Pact) :=
  p.contract==x.sale.id && p.payer==x.sale.buyer &&
  p.receiver==x.sale.seller && p.agreed

def effective (x : Folder) (p : Pact) (b : Incident) (breach d : Moment) :=
  matchesSale x p && p.made.through d && p.made != breach &&
  x.sale.due.earlier breach && x.payment.transferred.through breach && breach.through b.established
def Applies (x : Folder) (p : Pact) (b : Incident) (breach d : Moment) :=
  p.contract=x.sale.id ∧ p.payer=x.sale.buyer ∧
  p.receiver=x.sale.seller ∧ p.agreed=true ∧ p.made.through d=true ∧ p.made≠breach ∧
  x.sale.due.earlier breach=true ∧ x.payment.transferred.through breach=true ∧ breach.through b.established=true
theorem effective_iff (x p b breach d) : effective x p b breach d=true ↔ Applies x p b breach d := by
  simp [effective,matchesSale,Applies,and_assoc]

def basis : Base → Offset
  | .original => .original
  | .reduced => .penalty
  | .openQuestion => .undecided

def schedule (s : Side) (z loss : Nat) (r : Scope) (k : Base) (pre : Bool)
    (intent : IntentFinding) (v : Style) : Option (Parts × Nat) := do
  let n ← sanction r pre intent (v==.half) z
  let add ← extra (if v=.cumulative then .cumulative else basis k) z n loss
  return (splitCash s z n,add)

theorem above (s z l r k pre i) :
    schedule s z l r k pre i .cumulative=some (splitCash s z z,l) := by
  simp [schedule,sanction,extra]
theorem noDiscount (s z l k) :
    schedule s z l .author k true .intentional .half=some (splitCash s z z,l-z) := by
  cases k <;> simp [schedule,sanction,extra,basis]

theorem half (s h l r k pre i n) (pos : 0<h) :
    schedule s (2*h) l r k pre i .half=some (splitCash s (2*h) h,n) ↔
    r=.author ∧ (pre=false ∨ i=.absence) ∧
      extra (basis k) (2*h) h l=some n := by
  have inj (z : Nat) (a : splitCash s (2*h) z=splitCash s (2*h) h) : z=h := by
    have u := (two_accounts s (2*h) z).2
    rw [a,(two_accounts ..).2] at u
    exact u.symm
  have term := decrease r pre i true (2*h) h (by omega)
  simp only [schedule,beq_self_eq_true,Option.bind_eq_some]
  simp
  constructor
  · rintro ⟨y,q,u,p⟩
    have kg := inj _ p
    subst y
    exact ⟨(term.mp q).2.1,(term.mp q).2.2.1,u⟩
  · rintro ⟨a,b,c⟩
    exact ⟨h,term.mpr ⟨rfl,a,b,rfl⟩,c,rfl⟩

def altered (x : Folder) (b : Incident) (breach t d : Moment) (p : Pact)
    (r : Scope) (k : Base) (intent : IntentFinding) : Option Account := do
  if !effective x p b breach t then none else
  let y ← rights x b t d
  let s ← who x b.liable
  let (parts,add) ← schedule s (amount x.sale x.payment t) b.damages r k
    (p.made.earlier breach) intent p.style
  return {y with components:=parts,extra:=add}

theorem exact (x b breach t d p r k intent y) :
    altered x b breach t d p r k intent=some y ↔
    Applies x p b breach t ∧ ∃ a, Due x b t d a ∧ ∃ s, Party x b.liable s ∧
      ∃ z, schedule s (amount x.sale x.payment t) b.damages r k
        (p.made.earlier breach) intent p.style=some z ∧
        {a with components:=z.1,extra:=z.2}=y := by
  cases u : effective x p b breach t <;>
    simp [altered,←effective_iff,u,Option.bind_eq_some,bill,side]
end Dogma.Earnest.Right.Clause
