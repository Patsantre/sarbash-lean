import Dogma.InterestCredit




set_option autoImplicit false
namespace Dogma.Overdue.Compound.Pair
structure File where
  debt : Bond
  key : Key
  appliesTo : Bond
  terms : Terms
  fromTime : Moment
  firstDue : Moment
  reopen : Moment
  secondDue : Moment
  responsible : Bool
  payments : List (Item Delivery)
  carry : Evidence
  deriving Repr, DecidableEq

def charge (f : File) (r : Nat) :=
  let b := f.debt
  Bond.mk f.key b.deal b.key (.derived b.key) b.debtor b.creditor .doAct
    b.object (unitPrice b.units r)

def admitted (f : File) (r : Nat) :=
  f.appliesTo==f.debt && Foreign.money f.debt.object && f.debt.conduct==Mode.doAct &&
  f.debt.debtor != f.debt.creditor && f.key != f.debt.key && decide (0<f.debt.units) &&
  f.fromTime.earlier f.firstDue && f.firstDue.earlier f.reopen &&
  f.reopen.earlier f.secondDue && Trace.ordered f.payments &&
  (permitted f.terms) != Evidence.conflict && f.carry != Evidence.conflict &&
  f.payments.all fun e => !f.debt.direct e &&
    (!(charge f r).direct e || (f.firstDue.through e.time && e.time.earlier f.reopen))

theorem independent (f r) (a : admitted f r=true) :
    (charge f r).key ≠ f.debt.key ∧ (charge f r).basis=.derived f.debt.key ∧
    (charge f r).deal=f.debt.deal ∧ (charge f r).debtor=f.debt.debtor ∧
    (charge f r).creditor=f.debt.creditor ∧ (charge f r).object=f.debt.object ∧
    (∃ k, (charge f r).object=.money k) ∧ f.appliesTo=f.debt ∧
    Trace.Admissible f.payments ∧
    ∀ e ∈ f.payments, ¬ Qualifies f.debt e ∧
      (Qualifies (charge f r) e → f.firstDue.through e.time=true ∧ e.time.earlier f.reopen=true) := by
  simp only [admitted,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Foreign.money_iff,
    Trace.ordered_iff,List.all_eq_true,Bool.not_eq_true,Bool.or_eq_true,and_assoc] at a
  obtain ⟨i,j,_,_,k,_,_,_,_,m,_,_,g⟩ := a
  refine ⟨k,rfl,rfl,rfl,rfl,rfl,j,i,m,?_⟩
  intro e he
  obtain ⟨u,v⟩ := g e he
  rw [← direct_iff,← direct_iff]
  constructor
  · simpa using u
  intro b
  simpa [b] using v

def paid (f : File) (r : Nat) := volume (charge f r) f.reopen f.payments
def first (f : File) (r : Nat) : Period := ⟨f.debt.units,r,true,false,paid f r⟩
def last (f : File) (s : Nat) : Period := ⟨f.debt.units,s,true,f.responsible,0⟩
def forecast (f : File) (r s : Nat) :=
  if admitted f r then Credit.options f.terms f.carry [first f r,last f s] else []

theorem entries (f r s c a z) :
    (c,a,z) ∈ forecast f r s ↔ admitted f r=true ∧
    (permitted f.terms).allows c=true ∧ f.carry.allows a=true ∧
    ∃ n, Received (charge f r) f.reopen f.payments n ∧
      Credit.read c a [⟨f.debt.units,r,true,false,n⟩,last f s]=z := by
  by_cases h : admitted f r=true
  · simp [forecast,h,Credit.options_iff,← received_iff,first,paid]
  simp [forecast,h]

def openingBase (f : File) (r s : Nat) (c a : Bool) :=
  added c (Credit.advance c a Credit.start (first f r)).balance (last f s)

theorem surplus (f r s c a) :
    openingBase f r s c a =
      if c && f.responsible then (charge f r).units-paid f r else 0 := by
  cases c <;> cases a <;> cases h : f.responsible <;>
    simp [openingBase,first,last,h,Credit.advance,Credit.start,added,step,charge] <;> omega

theorem increases (f r s c a) : 0<openingBase f r s c a ↔
    c=true ∧ f.responsible=true ∧ paid f r<(charge f r).units := by
  rw [surplus]
  cases c <;> cases f.responsible <;> simp <;> omega

theorem accrued (f r s c a z) (h : (c,a,z) ∈ forecast f r s) :
    z.balance.earned=(charge f r).units + unitPrice (f.debt.units+openingBase f r s c a) s := by
  obtain ⟨_,_,_,n,k,e⟩ := (entries ..).mp h
  have eq : paid f r=n := (received_iff ..).mpr k
  have x : Credit.read c a [first f r,last f s]=z := by simpa only [first,eq] using e
  rw [← x]
  simp only [Credit.read,Credit.runFrom,List.foldl_cons,List.foldl_nil]
  rw [(Credit.one ..).2.2,(Credit.one ..).2.2]
  simp [charge,Credit.start,added,first,last,openingBase]
end Dogma.Overdue.Compound.Pair
