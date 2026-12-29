import Dogma.CommissionChange



set_option autoImplicit false
namespace Dogma.ByLaw.Failure
open Assumption.Defence (Time)
open Obligations

def incoming (x : File) (s : Time) : ClaimTransfer.Statutory.Case Key Person Object :=
  let b := x.right
  let m : IndependentGuarantee.Cession.Move Key Person :=
    ⟨b.key,b.debtor,b.creditor,x.principal,x.date⟩
  let f : ClaimTransfer.File Key Person Object :=
    {claim:=⟨b.key,b.debtor,b.creditor,b.object,b.units,true,.ordinary⟩,
     opening:=x.opening,completeThrough:=x.horizon,
     proposal:={id:=x.reference,move:=m,route:=.byLaw .other false},
     payments:=x.money,terms:={edition:=.book2016},opensBeforeEntries:=x.beforeEntries}
  {ledger:=f,basis:=.otherLaw 1002 (trigger x s) .whole}

def outgoing (x : File) : StatutoryDebt.Case Key Person Object :=
  let b := x.duty
  let f : DebtAssumption.Source Key Person Object :=
    {contract:=b.deal,claim:=⟨b.key,b.debtor,b.creditor,b.object,b.units,false,.ordinary⟩,
     exercise:={maturity:=.fixed ⟨x.date.day,x.date.day,Nat.le_refl _⟩},
     time:=x.opening,through:=x.horizon,includeOpening:=x.beforeEntries}
  {ref:=⟨b.deal,b.key,x.reference,b.debtor,b.creditor,x.date⟩,debt:=f,
   ground:=.commission x.declared ⟨x.deal,x.agent,x.principal,x.intended,x.instruction⟩,
   establishedThrough:=x.horizon,journal:=x.deliveries}

structure Result where
  holder : Person
  priceLeft : Nat
  doing : Person
  dutyLeft : Nat
  changed : Option Time
  deriving DecidableEq

abbrev AccountFile := StatutoryDebt.Case Key Person Object

def calculate (debt : AccountFile) (x : File) (t s : Time) : Option Result := do
  guard (applicable x s)
  let .ok a := (incoming x s).atTime t s | none
  let .ok p := debt.atTime t s | none
  let [h] := p.holders | none
  let .ok b := debt.balance t s (fun _ n => n) | none
  guard (decide (0<a.remaining ∧ 0<b.afterPayments))
  return ⟨a.holder,a.remaining,h.person,b.afterPayments,p.effective⟩

def PairOf (debt : AccountFile) (x : File) (t s : Time) (z : Result) :=
  applicable x s=true ∧ ∃ a p h b,
    (incoming x s).atTime t s=.ok a ∧ debt.atTime t s=.ok p ∧
    p.holders=[h] ∧ debt.balance t s (fun _ n => n)=.ok b ∧
    0<a.remaining ∧ 0<b.afterPayments ∧
    Result.mk a.holder a.remaining h.person b.afterPayments p.effective=z

theorem calculated (debt x t s z) : calculate debt x t s=some z ↔ PairOf debt x t s z := by
  cases a : (incoming x s).atTime t s with
  | error k => simp [calculate,PairOf,a,guard]
  | ok v =>
    cases p : debt.atTime t s with
    | error k => simp [calculate,PairOf,a,p,guard]
    | ok u =>
      cases hs : u.holders with
      | nil => simp [calculate,PairOf,a,p,hs,guard]
      | cons h tl =>
        cases tl with
        | cons j rest => simp [calculate,PairOf,a,p,hs,guard]
        | nil =>
          cases b : debt.balance t s (fun _ n => n) <;>
            simp [calculate,PairOf,a,p,hs,b,guard,and_assoc] <;> omega

def report (x t s) := calculate (outgoing x) x t s
def FromBoth (x t s z) := PairOf (outgoing x) x t s z
theorem source (x t s z) : report x t s=some z ↔ FromBoth x t s z :=
  calculated ..

theorem limits (x t s z) (ok : report x t s=some z) :
    0<z.priceLeft ∧ z.priceLeft≤x.right.units ∧ 0<z.dutyLeft ∧ z.dutyLeft≤x.duty.units := by
  obtain ⟨_,a,_,_,b,_,_,_,h,p,q,rfl⟩ := (source ..).mp ok
  have l : a.remaining + a.discharged=x.right.units := a.balanced
  exact ⟨p,Nat.le.intro l,q,((outgoing x).balanceBound _ _ _ _ h).1⟩

def conforms (x : File) (t s : Time) (z : Result) :=
  if replaceAt x t s then z.holder==x.principal && z.doing==x.principal && z.changed==some x.date
  else z.holder==x.agent && z.doing==x.agent && z.changed==none

def Moved (x : File) (z : Result) :=
  z.holder=x.principal ∧ z.doing=x.principal ∧ z.changed=some x.date

def Stays (x : File) (z : Result) :=
  z.holder=x.agent ∧ z.doing=x.agent ∧ z.changed=none

theorem jointly (x t s z) :
    conforms x t s z=true ↔
      (Change x t s ∧ Moved x z) ∨ (¬Change x t s ∧ Stays x z) := by
  rw [←whenAt]
  cases h : replaceAt x t s <;> simp [conforms,h,Moved,Stays,and_assoc]

def inspect (x t s) := (report x t s).map fun z => (z,conforms x t s z)
theorem successive (x : File) (t s : Time) (z : Result) :
    inspect x t s=some (z,true) ∧ Moved x z ↔
    FromBoth x t s z ∧ t.before x.date=false ∧ Given x s ∧ Moved x z := by
  have bad : Stays x z → ¬Moved x z := by
    rintro ⟨_,_,m⟩ ⟨_,_,n⟩
    simp [m] at n
  rw [←source]
  cases g : report x t s with
  | none => simp [inspect,g]
  | some a =>
    by_cases e : a=z
    · subst a
      simp [inspect,g,jointly,Change]
      constructor
      · rintro ⟨⟨⟨l,r⟩,_⟩|⟨_,f⟩,m⟩
        · exact ⟨l,r,m⟩
        · exact (bad f m).elim
      · rintro ⟨l,r,m⟩; exact ⟨.inl ⟨⟨l,r⟩,m⟩,m⟩
    simp [inspect,g,e]
end Dogma.ByLaw.Failure
