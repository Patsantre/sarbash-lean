import Dogma.PledgeDeedDates



set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Damage.Reliance.Ending



structure Before where
  debt : Bond
  guarantor : Person
  original : Scope
  since : Moment
  effective : Moment
  live : Evidence
  deriving DecidableEq, Repr

structure Deed where
  text : Release
  acceptedK : Moment
  acceptedOwner : Moment
  deriving DecidableEq, Repr

def permits (a : Before) (d : Deed) (t : Moment) :=
  let b := a.debt
  let p := a.original.lien
  let r := d.text
  a.live==.yes && Personal.distinct b.debtor b.creditor a.guarantor &&
  p.provider != a.guarantor && p.provider != b.creditor &&
  p.secured==b.key && decide (0<a.original.maximum) &&
  r.debt==b.key && r.deal==b.deal && r.collateral==p.id &&
  r.lender==b.creditor && r.owner==p.provider &&
  a.since.through a.effective && a.effective.earlier r.when_ &&
  a.since.through d.acceptedK && a.since.through d.acceptedOwner &&
  d.acceptedK.through r.when_ && d.acceptedOwner.through r.when_ && r.when_.through t &&
  r.assentK && r.assentOwner && r.otherConditions

def Grounds (a : Before) (d : Deed) (t : Moment) :=
  let b := a.debt
  let p := a.original.lien
  let r := d.text
  a.live=.yes ∧ Personal.distinct b.debtor b.creditor a.guarantor=true ∧
  p.provider≠a.guarantor ∧ p.provider≠b.creditor ∧
  p.secured=b.key ∧ 0<a.original.maximum ∧
  r.debt=b.key ∧ r.deal=b.deal ∧ r.collateral=p.id ∧
  r.lender=b.creditor ∧ r.owner=p.provider ∧
  a.since.through a.effective=true ∧ a.effective.earlier r.when_=true ∧
  a.since.through d.acceptedK=true ∧ a.since.through d.acceptedOwner=true ∧
  d.acceptedK.through r.when_=true ∧ d.acceptedOwner.through r.when_=true ∧
  r.when_.through t=true ∧ r.assentK=true ∧ r.assentOwner=true ∧ r.otherConditions=true

def zeroed (a : Before) : Scope := ⟨a.original.lien,0,none⟩
def atDate (a : Before) (d : Deed) (t : Moment) : Option (Moment × Scope) :=
  if permits a d t then some (d.text.when_,zeroed a) else none

theorem admitted (a d t) : permits a d t=true ↔ Grounds a d t := by
  simp [permits,Grounds,and_assoc]

theorem change (a d t x s) :
    atDate a d t=some (x,s) ↔ Grounds a d t ∧ x=d.text.when_ ∧ s=zeroed a := by
  unfold atDate
  rw [←admitted]
  cases h : permits a d t <;> simp [h]
  exact ⟨fun z => ⟨z.1.symm,z.2.symm⟩,fun z => ⟨z.1.symm,z.2.symm⟩⟩

theorem indifferent (a d t k) :
    atDate a {d with text:={d.text with surety:=k}} t=atDate a d t := rfl



structure Later where
  data : Inheritance.FileData
  offer : Option Offer
  file : Case
  capital : Net
  citizen : Bool

def before (f : Later) (old : Scope) (since start : Moment) (l : Evidence) : Before :=
  ⟨f.file.payment.primary.b,f.file.payment.i.surety,old,since,start,l⟩

def lossCase (f : Later) (old : Scope) (since start x : Moment) (s : Scope) : Input :=
  let p := old.lien
  let w := f.data.signed
  ⟨f.data,f.offer,f.file,old,s,
    ⟨f.file.payment.primary.b,f.file.payment.i.surety,p.provider,p.id,p.id,p.secured,
    p.provider,w,start,since,x,some w,.ended,true,f.citizen,false,f.capital,⟨0,0⟩⟩⟩

def casesFor (f : Later) (old : Scope) (since start : Moment) (l : Evidence) (d : Deed) :=
  (atDate (before f old since start l) d f.file.cut).map fun p =>
    lossCase f old since start p.1 p.2

def accepted (f : Later) (old : Scope) (since start : Moment) (l : Evidence) (d : Deed)
    (w : From) (law : Lost.Reading) (e : Expectation) (m : Measure) :=
  (casesFor f old since start l d).toList.bind fun c => review w law c e none m

theorem link (f old since start l d w law e m a b) :
    (a,b) ∈ accepted f old since start l d w law e m ↔
    Grounds (before f old since start l) d f.file.cut ∧
    Supported w law (lossCase f old since start d.text.when_ (zeroed (before f old since start l)))
      e none m a b := by
  unfold accepted casesFor atDate
  rw [←admitted]
  split <;> simp_all [Option.toList,review_iff]

theorem noVeto (f old since start l d w law e m k) :
    accepted f old since start l {d with text:={d.text with surety:=k}} w law e m =
    accepted f old since start l d w law e m := rfl

end Dogma.Personal.Transfer.Collateral.Damage.Reliance.Ending
