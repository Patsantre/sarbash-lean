import Dogma.SecondaryPerformance


set_option autoImplicit false
namespace Dogma.Secondary.Triangle

structure Title where
  creditor : Person
  debtor : Person
  deal : Deal
  debt : Key
  paid : Key
  start : Moment
  amount : Nat
  deriving Repr, DecidableEq

inductive Next where
  | exhausted | recourse (t : Title) | security (atMost : Nat)
  deriving Repr, DecidableEq

def title (p : Payment) (n : Nat) : Title :=
  let a := p.x.file.relation
  ⟨a.additional,a.debt.debtor,a.debt.deal,a.debt.key,p.actual.uid,p.actual.time,n⟩

def normal (p : Payment) (f : Flow) :=
  if f.used=0 then Next.exhausted else
  match Warning.defaultRoute p.x.file.relation.basis with
  | .recourse => Next.recourse (title p f.used)
  | .assigned => Next.security f.used

def consequence (p : Payment) :=
  (ledger p p.x.file.relation.debt.units).map (normal p)

theorem acquired (p z) : consequence p=some (.recourse z) ↔
    Warning.defaultRoute p.x.file.relation.basis=.recourse ∧
    ∃ f,ledger p p.x.file.relation.debt.units=some f ∧ 0<f.used ∧ z=title p f.used := by
  cases j : ledger p p.x.file.relation.debt.units with
  | none => simp [consequence,j]
  | some f =>
    cases k : Warning.defaultRoute p.x.file.relation.basis <;>
      by_cases h : f.used=0 <;> simp [consequence,j,normal,k,h,Nat.pos_iff_ne_zero] <;>
      exact eq_comm

theorem onlyAfter {p z} (h : consequence p=some (.recourse z)) :
    p.x.demand.time.earlier z.start=true ∧ z.start.through p.cut=true ∧
    z.creditor=p.x.demand.what.against ∧ z.debtor=p.x.file.relation.debt.debtor ∧
    z.paid=p.actual.uid ∧ paidToCreditor p=true ∧
    0<z.amount ∧ z.amount≤p.actual.what.units ∧ z.amount≤p.x.file.relation.bound ∧
    z.amount≤p.x.demand.what.amount ∧
    z.amount + min p.x.file.relation.debt.units
      (p.x.file.relation.debt.units-p.x.demand.what.amount+further p) ≤
        p.x.file.relation.debt.units := by
  obtain ⟨_,f,k,x,rfl⟩ := (acquired ..).mp h
  obtain ⟨m,a,b,c,_,d,g,_⟩ := balanced k
  obtain ⟨u,_,r,l,j,rfl⟩ := (closed ..).mp k
  have payment := (Warning.paid_iff ..).mp u.2.1
  have party := (identity ((hearing ..).mpr l)).2.1
  refine ⟨payment.1,payment.2.1,party.symm,rfl,rfl,m,x,?_,g,d,?_⟩
  · exact a ▸ b.symm ▸ Nat.le_add_right _ _
  · simp only [title,compute,initial,j]
    simp only [compute,initial,j] at c
    omega

theorem security {p : Payment} {b : Bool} (k : p.x.file.relation.basis=.security b)
    (z : Title) : consequence p≠some (.recourse z) := by
  simp [acquired,k,Warning.defaultRoute]

end Dogma.Secondary.Triangle
