import Dogma.OverlapTests
import Dogma.Compound


set_option autoImplicit false
namespace Dogma.Overdue.Compound
structure Terms where
  law : Evidence
  stipulation : Evidence
  debtor : Evidence
  creditor : Evidence
  deriving DecidableEq, Repr

def regimes (t : Terms) := t.law.options.bind fun l =>
  t.stipulation.options.bind fun a =>
    t.debtor.options.bind fun d =>
      t.creditor.options.map fun c => Interest.Compound.liabilityRule l (d && c) a
def permitted (t : Terms) := Evidence.conclude (regimes t) id
theorem scenarios (t b) : (permitted t).allows b=true ↔
    ∃ l a d c, t.law.allows l=true ∧ t.stipulation.allows a=true ∧
      t.debtor.allows d=true ∧ t.creditor.allows c=true ∧
      Interest.Compound.liabilityRule l (d && c) a=b := by
  simp only [permitted,Evidence.conclude_iff,id_eq,regimes,Joint.collect,List.mem_map,
    Evidence.option_iff,exists_eq_right]
  constructor
  · rintro ⟨l,i,a,j,d,k,c,m,e⟩
    exact ⟨l,a,d,c,i,j,k,m,e⟩
  rintro ⟨l,a,d,c,i,j,k,m,e⟩
  exact ⟨l,i,a,j,d,k,c,m,e⟩
theorem available (t) : (permitted t).allows true=true ↔
    ∃ l a d c, t.law.allows l=true ∧ t.stipulation.allows a=true ∧
      t.debtor.allows d=true ∧ t.creditor.allows c=true ∧
      (l=true ∨ d=true ∧ c=true ∧ a=true) := by
  simp only [scenarios,Interest.Compound.liability_iff,Bool.and_eq_true,and_assoc]

structure Period where
  capital : Nat
  perTenThousand : Nat
  mature : Bool
  answerable : Bool
  interestPaid : Nat
  deriving DecidableEq, Repr
structure State where
  earned : Nat
  matured : Nat
  paid : Nat
  deriving DecidableEq, Repr
def State.unpaid (s : State) := s.earned-s.paid
def added (b : Bool) (s : State) (p : Period) :=
  if b && p.answerable then s.matured-s.paid else 0
def unitPrice (n r : Nat) := (n*r+5000)/10000
def step (b : Bool) (s : State) (p : Period) : State :=
  let x := unitPrice (p.capital+added b s p) p.perTenThousand
  let due := s.earned+x
  ⟨due,if p.mature then due else s.matured,s.paid+p.interestPaid⟩

def fromState (b : Bool) (s : State) (ps : List Period) := ps.foldl (step b) s
def run (b ps) := fromState b ⟨0,0,0⟩ ps
def possibilities (t : Terms) (ps : List Period) :=
  (permitted t).options.map fun b => run b ps

theorem opening (b s p) : 0<added b s p ↔
    b=true ∧ p.answerable=true ∧ s.paid<s.matured := by
  cases b <;> cases h : p.answerable <;> simp [added,h] <;> omega
theorem priced (b s p) : (step b s p).earned-s.earned=
    unitPrice (p.capital+added b s p) p.perTenThousand ∧
    (step b s p).paid=s.paid+p.interestPaid := by simp [step]; omega
theorem round (n r x : Nat) :
    unitPrice n r=x ↔ x*10000≤n*r+5000 ∧ n*r+5000<(x+1)*10000 := by
  simp only [unitPrice]; omega
theorem covered (b ps s) (h : s.matured≤s.earned) :
    (fromState b s ps).matured≤(fromState b s ps).earned ∧
    s.earned≤(fromState b s ps).earned ∧ s.paid≤(fromState b s ps).paid := by
  induction ps generalizing s with
  | nil => exact ⟨h,Nat.le_refl _,Nat.le_refl _⟩
  | cons p ps ih =>
    have a : (step b s p).matured≤(step b s p).earned := by simp [step]; split <;> omega
    have k := ih _ a
    simp only [fromState,List.foldl_cons] at *
    exact ⟨k.1,Nat.le_trans (Nat.le_add_right _ _) k.2.1,
      Nat.le_trans (Nat.le_add_right _ _) k.2.2⟩

theorem code (t ps z) : z ∈ possibilities t ps ↔
    ∃ b, (permitted t).allows b=true ∧ run b ps=z := by
  simp [possibilities,List.mem_map,Evidence.option_iff]
theorem across (t ps qs z) : z ∈ possibilities t (ps++qs) ↔
    ∃ b, (permitted t).allows b=true ∧ fromState b (run b ps) qs=z := by
  simp [code,run,fromState,List.foldl_append]
theorem uncertain (t ps) (h : permitted t=.unknown) :
    (∃ x y, x ∈ possibilities t ps ∧ y ∈ possibilities t ps ∧ x.earned≠y.earned) ↔
      (run false ps).earned≠(run true ps).earned := by
  constructor
  · rintro ⟨x,y,i,j,k⟩ e
    obtain ⟨a,_,rfl⟩ := (code ..).mp i
    obtain ⟨b,_,rfl⟩ := (code ..).mp j
    cases a <;> cases b <;> simp [e] at k
  exact fun f => ⟨_,_,(code ..).mpr ⟨false,by rw [h]; rfl,rfl⟩,
    (code ..).mpr ⟨true,by rw [h]; rfl,rfl⟩,f⟩
end Dogma.Overdue.Compound
