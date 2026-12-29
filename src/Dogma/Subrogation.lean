import Dogma.PleaRank
import Dogma.CessionSource
set_option autoImplicit false
namespace Dogma.Personal.Transfer
open Cession (Right Move Receipt)
structure Fund where
  i : Instrument
  active : Bool
  primary : Right
  move : Move
  paid : Receipt
  alreadySpent : Nat

  secured : Bond
def basis (f : Fund) : Cession.Basis :=
  .expense (.surety f.primary.b f.i.surety) f.paid
def remaining (f : Fund) :=
  ((f.i.totalPaymentLimit.map (·-f.alreadySpent)).getD f.primary.b.units)
def monetary (b : Bond) := Cession.onMoney b

def Pecuniary (b : Bond) := b.conduct=.doAct ∧ ∃ unit, b.object=.money unit

theorem monetary_iff (b) : monetary b=true ↔ Pecuniary b := by
  cases h : b.object <;> simp [monetary,Cession.onMoney,Pecuniary,h]



def authentic (f : Fund) (t : Moment) :=
  let i := f.i
  let r := f.primary
  let m := f.move
  let e := f.paid
  let valid := match i.check with | .ok _ => true | _ => false
  valid && i.selects r.b.key r.b.debtor r.b.creditor && f.active &&
    (i.id == m.id) && decide (i.effectiveFrom≤m.date.day) &&
    i.activeOn m.date.day && decide (Cession.inspect r m t=.pass) &&
    Cession.dueTo r m (basis f) && decide (e.attributed≤remaining f ∧ e.attributed≤r.b.units) &&
    ({f.secured with units:=r.b.units} == r.b)
def Law (f : Fund) (t : Moment) :=
  Founded f.i ∧ f.i.selects f.primary.b.key f.primary.b.debtor f.primary.b.creditor=true ∧
  f.active=true ∧ f.i.id=f.move.id ∧ f.i.effectiveFrom≤f.move.date.day ∧
  f.i.activeOn f.move.date.day=true ∧ f.move.date.through t=true ∧
  Cession.Matches f.primary f.move ∧ 0<f.primary.b.units ∧ f.primary.char=.ordinary ∧
  (f.primary.b.key=f.move.key ∧ f.i.surety=f.move.next ∧ f.i.surety≠f.move.debtor) ∧
  Cession.Paid f.primary f.move f.paid ∧
  f.paid.attributed≤remaining f ∧ f.paid.attributed≤f.primary.b.units ∧
  Pecuniary f.primary.b ∧ {f.secured with units:=f.primary.b.units}=f.primary.b

theorem authentic_iff (f : Fund) (t : Moment) : authentic f t=true ↔ Law f t := by
  unfold Law
  rw [←founded]
  cases h : f.i.check with
  | error => simp [authentic,h]
  | ok u =>
    cases u
    simp [authentic,h,Cession.pass_iff,basis,Cession.trigger_iff,Cession.Trigger,Cession.Support,Cession.Suitable,monetary_iff,Pecuniary,and_assoc]
    intros
    exact ⟨fun ⟨x,y,k,h,z⟩ => ⟨k,h,x,y,z⟩,fun ⟨k,h,x,y,z⟩ => ⟨x,y,k,h,z⟩⟩

structure Result where
  held : Nat
  successor : Bond
  terms : Replacement.Attributes
  date : Moment
  deriving Repr, DecidableEq

def made (f : Fund) : Result :=
  let n := Cession.count f.primary (basis f)
  let b := f.primary.b
  ⟨b.units-n,{b with creditor:=f.i.surety,units:=n},f.primary.terms,f.move.date⟩
def result (f : Fund) (t : Moment) := if authentic f t then some (made f) else none
theorem title (f : Fund) (t : Moment) (z : Result) :
    result f t=some z ↔ Law f t ∧ made f=z := by simp [result,authentic_iff]

theorem extent (f : Fund) (t : Moment) (z : Result) (ok : result f t=some z) :
    z.successor.key=f.primary.b.key ∧ z.successor.source=f.primary.b.source ∧
    z.successor.debtor=f.i.debtor ∧ z.successor.creditor=f.i.surety ∧
    z.terms=f.primary.terms ∧ z.date=f.move.date ∧
    z.successor.units=f.paid.attributed ∧ z.held+z.successor.units=f.primary.b.units ∧
    (z.held=0 ↔ f.primary.b.units=f.paid.attributed) := by
  obtain ⟨h,rfl⟩ := (title ..).mp ok
  obtain ⟨_,sel,_,_,_,_,_,_,_,_,_,_,_,le,_⟩ := h
  have debtor := ((selected ..).mp sel).1
  simp [made,Cession.count,basis,debtor,Nat.min_eq_right le]
  <;> omega

theorem moneyPaid (f t z) (h : result f t=some z) :
    ∃ currency, f.primary.b.conduct=.doAct ∧ f.primary.b.object=.money currency ∧
      f.paid.delivery.what.object=.money currency ∧
      z.successor.conduct=.doAct ∧ z.successor.object=.money currency := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,p,_,_,⟨k,u,v⟩,_⟩,rfl⟩ := (title ..).mp h
  exact ⟨u,k,v,p.2.2.2.2.2.2.1.trans v,k,v⟩

theorem fixedInstrument (f t z) (h : result f t=some z) :
    {f.secured with units:=f.primary.b.units}=f.primary.b ∧
    z.successor={f.secured with creditor:=f.i.surety,units:=f.paid.attributed} := by
  have u := (extent _ _ _ h).2.2.2.2.2.2.1
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,e⟩,rfl⟩ := (title ..).mp h
  refine ⟨e,?_⟩
  have eq := congrArg (fun (b : Bond) => {b with creditor:=f.i.surety,units:=(made f).successor.units}) e
  rw [←u]
  exact eq.symm

structure Pledge where
  id : Key
  secured : Key
  provider : Person
  deriving Repr, DecidableEq
def securedAmount (z : Result) (g : Pledge) :=
  if z.terms.security=some g.id ∧ z.successor.key=g.secured then z.successor.units else 0
theorem provider (z : Result) (g : Pledge) (p : Person) :
    securedAmount z g=securedAmount z {g with provider:=p} := rfl

def band (debt protectedSize paid : Nat) :=
  (throughZero (min protectedSize paid)).filter fun n => decide (paid-n≤debt-protectedSize)
theorem band_iff (d p x n : Nat) (s : p≤d) :
    n ∈ band d p x ↔ p+x-d ≤ n ∧ n ≤ min p x := by
  simp [band,throughZero_iff,List.mem_filter];omega

def credit (amount : Nat) : Fund :=
  ⟨bank,true,⟨loan 7 100,.ordinary,⟨⟨1,0⟩,some 10,some 9⟩⟩,
   ⟨100,11,7,0,1,2,⟨2,1⟩⟩,⟨100,⟨5,11,⟨2,1⟩,⟨7,2,1,.money 1,amount⟩⟩,amount⟩,0,loan 7 100⟩
def peek (f : Fund) := (result f ⟨2,1⟩).map fun z =>
  (z.held,z.successor.units,securedAmount z ⟨9,7,0⟩,securedAmount z ⟨9,7,3⟩,z.terms.interestTerms)
def altered (f : Fund) (o : Object) (v : Mode) : Fund :=
  let e := f.paid.delivery
  {f with
    primary:={f.primary with b:={f.primary.b with object:=o,conduct:=v}}
    paid:={f.paid with delivery:={e with what:={e.what with object:=o}}}}

theorem noSubstitution :
    peek (altered (credit 40) (.work 9) .doAct)=none ∧
    peek (altered (credit 40) (.thing 9) .doAct)=none ∧
    peek (altered (credit 40) (.money 1) .abstain)=none ∧
    peek {credit 101 with paid:={(credit 101).paid with attributed:=100}}=
      some (0,100,100,100,some 10) := by
  repeat' first | apply And.intro | rfl

theorem examples :
    peek (credit 40)=some (60,40,40,40,some 10) ∧ peek (credit 100)=some (0,100,100,100,some 10) ∧
    peek (credit 0)=none ∧ peek (credit 101)=none ∧
    peek {credit 40 with active:=false}=none ∧ peek {credit 40 with alreadySpent:=61}=none ∧
    peek {credit 40 with move:={(credit 40).move with debtor:=3}}=none ∧
    peek {credit 40 with paid:={ (credit 40).paid with basis:=8 }}=none ∧
    peek {credit 40 with paid:=⟨100,⟨5,11,⟨2,1⟩,⟨7,3,1,.money 1,40⟩⟩,40⟩}=none ∧
    result (credit 40) ⟨2,0⟩=none ∧ 0 ∈ band 100 60 40 ∧ 40 ∈ band 100 60 40 := by
  repeat' first | apply And.intro | decide
end Dogma.Personal.Transfer
