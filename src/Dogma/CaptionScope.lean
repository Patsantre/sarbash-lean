import Dogma.JointCaptionProof


set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Personal.Routes.JointPrincipal.Caption.Scope
open Promise Choice Tape

def main (f : File) := f.cover.guaranty.covers .principal
def more (f : File) := f.cover.guaranty.covers f.component

def keep (f : File) (x : Parts) : Parts :=
  ⟨if main f then x.capital else 0,if more f then x.interest else 0⟩

def Supported (f : File) (x : Parts) :=
  (main f = false → x.capital = 0) ∧ (more f = false → x.interest = 0)

theorem keep_iff (f x) : keep f x = x ↔ Supported f x := by
  cases x
  cases a : main f <;> cases b : more f <;> simp [Supported,keep,a,b,eq_comm (a:=0)]

def fund (f : File) :=
  f.cover.guaranty.totalPaymentLimit.all fun n =>
    decide (f.cover.spent + (keep f f.due).total ≤ n)

def ready (f : File) :=
  f.component != .principal && contract f.cover.guaranty.formation &&
  f.cover.guaranty.route==.solidary && f.special==.no &&
  f.packet.debt.file.defaultAt==some f.packet.due &&
  f.packet.debt.component==.principal && f.cover.guaranty.id != f.packet.debt.principal.key &&
  decide (0<f.packet.debt.due) && decide (0<f.additional) && decide (Basis f.packet.debt) &&
  (main f || more f) &&
  (!main f || eligible (prepare f.cover f.packet.debt f.packet.cut)) &&
  (!more f || eligible (prepare f.cover f.supplement.debt f.packet.cut)) && fund f

structure Opening (f : File) : Prop where
  unique : f.component ≠ .principal
  written : contract f.cover.guaranty.formation=true
  route : f.cover.guaranty.route=.solidary
  noException : f.special=.no
  defaultAt : f.packet.debt.file.defaultAt=some f.packet.due
  capital : f.packet.debt.component=.principal
  separate : f.cover.guaranty.id≠f.packet.debt.principal.key
  positive : 0<f.packet.debt.due
  accrued : 0<f.additional
  basis : Basis f.packet.debt
  one : main f = true ∨ more f = true
  first : main f = true → Within f.cover f.packet.debt f.packet.cut
  second : more f = true → Within f.cover f.supplement.debt f.packet.cut
  funds : ∀ n, f.cover.guaranty.totalPaymentLimit=some n →
    f.cover.spent+(keep f f.due).total ≤ n

theorem ready_iff (f) : ready f = true ↔ Opening f := by
  have fuel : fund f = true ↔ ∀ n, f.cover.guaranty.totalPaymentLimit=some n →
      f.cover.spent+(keep f f.due).total ≤ n := by
    cases e : f.cover.guaranty.totalPaymentLimit <;> simp [fund,e,Option.all]
  have mask (a b : Bool) : (!a || b) = true ↔ (a=true → b=true) := by cases a <;> simp
  simp only [ready,Bool.and_eq_true,mask,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,
    within_iff,fuel,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e,g,h,i,j,k,l,m,n,o⟩ => ⟨a,b,c,d,e,g,h,i,j,k,l,m,n,o⟩,
    fun ⟨a,b,c,d,e,g,h,i,j,k,l,m,n,o⟩ => ⟨a,b,c,d,e,g,h,i,j,k,l,m,n,o⟩⟩

theorem included {f} (a : Opening f) :
    (Within f.cover f.packet.debt f.packet.cut ↔ main f=true) ∧
    (Within f.cover f.supplement.debt f.packet.cut ↔ more f=true) := by
  refine ⟨⟨fun h => ?_,a.first⟩,⟨fun h => h.2.2.2.2.2.2.2.1,a.second⟩⟩
  have k := h.2.2.2.2.2.2.2.1
  rw [a.capital] at k
  exact k

theorem full (f) (m : main f = true) (b : more f = true) :
    Opening f ↔ Caption.Opening f := by
  have e := (keep_iff f f.due).mpr (by simp [Supported,m,b])
  constructor
  · intro a
    have u := a.funds
    rw [e] at u
    exact ⟨a.unique,a.written,a.route,a.noException,a.defaultAt,a.capital,a.separate,
      a.positive,a.accrued,a.first m,a.second b,u⟩
  intro a
  refine ⟨a.unique,a.written,a.route,a.noException,a.defaultAt,a.capital,a.separate,
    a.positive,a.accrued,a.main.2.2.2.2.2.2.2.2.1,.inl m,fun _ => a.main,fun _ => a.extra,?_⟩
  rw [e];exact a.funds


def bond (f : File) : Side → Bond
  | .debtor => title f.columns .debtor
  | .surety => {title f.columns .surety with units:=(keep f f.due).total}

theorem titles (f) (h : Opening f) :
    (bond f .debtor).key ≠ (bond f .surety).key ∧
    (bond f .debtor).debtor ≠ (bond f .surety).debtor ∧
    (bond f .debtor).creditor = (bond f .surety).creditor ∧
    (bond f .surety).basis=.accessory ∧
    ∀ s, (bond f s).object=.money f.packet.debt.currency ∧ (bond f s).conduct=.doAct := by
  have p : Founded f.cover.guaranty ∧ f.packet.debt.principal=f.packet.debt.file.debt ∧
      f.packet.debt.file.debt.debtor=f.cover.guaranty.debtor ∧
      f.packet.debt.file.debt.creditor=f.cover.guaranty.creditor := by
    rcases h.one with g|g
    · obtain ⟨u,_,_,_,_,b,_,_,_,d,c,_⟩ := h.first g
      exact ⟨u,b,d,c⟩
    obtain ⟨u,_,_,_,_,b,_,_,_,d,c,_⟩ := h.second g
    exact ⟨u,b,d,c⟩
  obtain ⟨fo,b,d,c⟩ := p
  refine ⟨Ne.symm h.separate,?_,?_,rfl,?_⟩
  · simp only [bond,title,File.columns,b,d];exact fo.1
  · simp only [bond,title,File.columns,b,c]
  intro s
  cases s
  · simp only [bond,title,File.columns,b]
    exact ⟨(h.basis h.capital).2.1,(h.basis h.capital).1⟩
  exact ⟨rfl,rfl⟩

end Dogma.Personal.Routes.JointPrincipal.Caption.Scope
