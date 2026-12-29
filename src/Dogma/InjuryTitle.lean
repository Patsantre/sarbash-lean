import Dogma.InjuryPlace
import Dogma.CessionIdentity
set_option autoImplicit false
namespace Dogma.One.Injury.Title




structure Obligation where
  occurrence : Key
  deal : Deal
  born : Moment
  basis : Ground
  debtor : Person
  creditor : Person
  repair : Injury
  deriving Repr, DecidableEq

def arise (e : Item Event) (s : Site) (t : Moment) : Option Obligation := do
  if !e.time.through t then none else
    let pair ← positions e s
    let g ← Origin.catalog .explanation ⟨e.what.harm,.damage,.none⟩
    some ⟨e.uid,e.deal,e.time,g,pair.1,pair.2,e.what.interest⟩

def Delict (e : Item Event) (s : Site) (t : Moment) :=
  e.time.through t=true ∧ e.what.harm=true ∧ e.what.caused=true ∧ e.what.wrongful=true ∧
    e.what.actor≠e.what.affected ∧ e.what.interest=s.interest ∧
    s.holder=e.what.affected ∧ s.asOf=e.time

def content (e : Item Event) : Obligation :=
  ⟨e.uid,e.deal,e.time,.injury,e.what.actor,e.what.affected,e.what.interest⟩

theorem arise_iff (e s t z) :
    arise e s t=some z ↔ Delict e s t ∧ z=content e := by
  constructor
  · unfold arise
    split
    · intro h; cases h
    · next time =>
      intro h
      obtain ⟨⟨d,c⟩,p,q⟩ := Option.bind_eq_some.mp h
      obtain ⟨a,b,w,r,u,m,l,rfl,rfl⟩ := (roles ..).mp p
      have i : e.time.through t=true := by simpa using time
      refine ⟨⟨i,a,b,w,r,u,m,l⟩,?_⟩
      simpa [Origin.catalog,a,m,content,eq_comm] using q
  · rintro ⟨⟨i,a,b,w,r,u,m,l⟩,rfl⟩
    have g := (roles e s e.what.actor e.what.affected).mpr ⟨a,b,w,r,u,m,l,rfl,m⟩
    simp [arise,i,g,a,Origin.catalog,content]

theorem exists_iff (e s t) : (∃ z, arise e s t=some z) ↔ Delict e s t := by
  simp [arise_iff]

theorem parties {e s t z} (h : arise e s t=some z) :
    z.debtor=e.what.actor ∧ z.creditor=s.holder ∧ z.debtor≠z.creditor ∧
    z.repair=s.interest ∧ z.basis=.injury ∧ z.occurrence=e.uid ∧ z.born=e.time := by
  obtain ⟨⟨_,_,_,_,u,v,w,_⟩,rfl⟩ := (arise_iff ..).mp h
  exact ⟨rfl,w.symm,u,v,rfl,rfl,rfl⟩

theorem stable {e s t z} (h : arise e s t=some z) (u : Moment) :
    arise e s u=some z ↔ e.time.through u=true := by
  obtain ⟨⟨_,i⟩,rfl⟩ := (arise_iff ..).mp h
  rw [arise_iff]; simp [Delict,i]



structure Assessment where
  incident : Key
  matter : Deal
  time : Moment
  debtor : Person
  creditor : Person
  interest : Injury
  amount : Nat
  currency : Nat
  terms : Replacement.Attributes
  deriving Repr, DecidableEq

def fits (z : Obligation) (a : Assessment) (t : Moment) :=
  a.incident == z.occurrence && a.matter == z.deal && z.born.through a.time &&
    a.time.through t && a.debtor == z.debtor && a.creditor == z.creditor &&
    a.interest == z.repair && decide (0<a.amount)

def Determined (z : Obligation) (a : Assessment) (t : Moment) :=
  a.incident=z.occurrence ∧ a.matter=z.deal ∧ z.born.through a.time=true ∧
    a.time.through t=true ∧ a.debtor=z.debtor ∧ a.creditor=z.creditor ∧
    a.interest=z.repair ∧ 0<a.amount

theorem fits_iff (z a t) : fits z a t=true ↔ Determined z a t := by
  simp [fits,Determined,and_assoc]

def liquid (z : Obligation) (a : Assessment) : Bond :=
  ⟨z.occurrence,z.deal,z.occurrence,z.basis,z.debtor,z.creditor,.doAct,.money a.currency,a.amount⟩

def value (e : Item Event) (s : Site) (t : Moment) (opt : Option Assessment) : Option Bond := do
  let z ← arise e s t
  let a ← opt
  if fits z a t then some (liquid z a) else none

theorem value_iff (e s t opt b) : value e s t opt=some b ↔
    Delict e s t ∧ ∃ a, opt=some a ∧ Determined (content e) a t ∧ b=liquid (content e) a := by
  have g (z a) : (if fits z a t then some (liquid z a) else none)=some b ↔
      Determined z a t ∧ b=liquid z a := by
    rw [←fits_iff]; cases fits z a t <;> simp [eq_comm]
  simp [value,Option.bind_eq_some,arise_iff,g,and_assoc]

theorem propertyDebt {e s t opt b}
    (h : value e s t opt=some b) (i : Key) (k : e.what.interest=.property i)
    (c : b.object=.money 1) :
    Gain.indemnity (asDamage e i b.units)=some b ∧ s.interest=.property i := by
  obtain ⟨⟨_,_,ca,wr,ne,j,_⟩,a,_,⟨_,_,_,_,_,_,_,pos⟩,rfl⟩ := (value_iff ..).mp h
  change Object.money a.currency=Object.money 1 at c
  have n := Object.money.inj c
  refine ⟨(Gain.indemnity_iff ..).mpr ⟨ne,ca,wr,pos,?_⟩,j.symm.trans k⟩
  simp [asDamage,content,liquid,n]

end Dogma.One.Injury.Title
