import Dogma.RiskBallot
import Dogma.CessionSource



set_option autoImplicit false
namespace Dogma.Indemnify.Title
inductive Extent where | proportional | whole | afterFull | lastProvider deriving Repr, DecidableEq
structure File where
  terms : Agreement
  cause : Incident
  damage : Loss
  original : Cession.Right
  event : Key
  unit : Key
  existsClaim : Bool
  wrongful : Bool
  sameLoss : Bool
  ballot : Option Ballots.Record := none
  deriving DecidableEq, Repr

def provider (f : File) := f.terms.group.obligor.person
def victim (f : File) := f.terms.group.claimant.person
def sameCase (f : File) :=
  f.original.b.creditor==victim f && f.original.b.debtor != victim f &&
    f.original.b.debtor != provider f && provider f != victim f &&
    f.original.b.object==Object.money f.terms.currency &&
    f.original.b.conduct==Mode.doAct && f.original.char==.ordinary &&
    f.original.b.basis==Ground.injury && f.existsClaim &&
    f.original.b.key != f.terms.duty && f.event==f.cause.key && f.unit==f.damage.unit &&
    f.original.b.source==f.cause.key && f.damage.event==f.cause.key &&
    f.damage.bearer==victim f && f.damage.currency==f.terms.currency
theorem identity (f) : sameCase f=true ↔
    f.original.b.creditor=victim f ∧ f.original.b.debtor≠victim f ∧
    f.original.b.debtor≠provider f ∧ provider f≠victim f ∧
    f.original.b.object=.money f.terms.currency ∧ f.original.b.conduct=.doAct ∧
    f.original.char=.ordinary ∧ f.original.b.basis=.injury ∧ f.existsClaim=true ∧
    f.original.b.key≠f.terms.duty ∧ f.event=f.cause.key ∧ f.unit=f.damage.unit ∧
    f.original.b.source=f.cause.key ∧ f.damage.event=f.cause.key ∧
    f.damage.bearer=victim f ∧ f.damage.currency=f.terms.currency := by
  simp [sameCase,and_assoc]

def gross (f : File) (w : Window) :=
  if !sameCase f then none else
    match f.terms.risk with
    | .vote p _ =>
      if f.original.b.debtor=p then Ballots.result w f.terms f.cause [f.damage] f.ballot else none
    | _ => obligationAmount .both .included w f.terms f.cause [f.damage] .afterReturns

theorem fromVote (f : File) (w : Window) (n p choice) (h : f.terms.risk=.vote p choice) (pos : 0<n) :
    gross f w=some n ↔ sameCase f=true ∧ f.original.b.debtor=p ∧
      ∃ r, f.ballot=some r ∧ Ballots.Identified w f.terms f.cause r ∧
        occurs .both .included f.terms f.cause w.cut=true ∧ w.cut.through w.seen=true ∧
        r.choice.vote≠choice ∧ Indemnify.amount w f.terms f.cause [f.damage] .occurrence=some n := by
  rw [← Ballots.vote_iff _ _ _ _ _ _ _ _ h pos]
  cases g : sameCase f <;> by_cases q : f.original.b.debtor=p <;> simp [gross,h,g,q]

structure State where
  retained : Nat
  moved : Nat
  toVictim : Nat
  toProvider : Nat
  covered : Nat
  unused : Nat
  deriving DecidableEq, Repr
def start (f : File) : State := ⟨f.original.b.units,0,0,0,0,0⟩
def State.account (s : State) := s.retained+s.moved+s.toVictim+s.toProvider
def State.recovery (s : State) := s.covered+s.toVictim
def State.given (s : State) := s.toVictim+s.toProvider+s.covered+s.unused

def credit (n : Nat) (s : State) (e : Item Delivery) := min (n-s.recovery) e.what.units
def request (v : Extent) (n : Nat) (s : State) (e : Item Delivery) :=
  let k := credit n s e
  match v with
  | .proportional => k
  | .whole => if 0<k then s.retained else 0
  | .afterFull => if 0<k ∧ s.covered+k=n then s.retained else 0
  | .lastProvider => if 0<k ∧ s.recovery+k=n then s.retained else 0

def prior (f : File) (s : State) :=
  {f.original with b:={f.original.b with units:=s.retained}}
def paid (f : File) (n : Nat) (e : Item Delivery) := (obligation f.terms n).direct e
def source (f : File) (p : Extent) (n : Nat) (s : State) (e : Item Delivery) : Cession.Event :=
  let r := f.original.b
  ⟨⟨e.uid,r.deal,r.key,r.debtor,r.creditor,provider f,e.time⟩,
    .statute true (sameCase f && f.wrongful && f.sameLoss && paid f n e && f.damage.since.through e.time)
      (provider f) (request p n s e),some e.time⟩
def assign (f : File) (p : Extent) (n : Nat) (s : State) (e : Item Delivery) :=
  Cession.change (prior f s) (source f p n s e) e.time true

theorem passes (f p n s e z) : assign f p n s e=some z ↔
    sameCase f=true ∧ f.wrongful=true ∧ f.sameLoss=true ∧
    Qualifies (obligation f.terms n) e ∧ f.damage.since.through e.time=true ∧
    0<s.retained ∧ 0<request p n s e ∧
    Cession.Split (prior f s) (source f p n s e).move (min s.retained (request p n s e)) z := by
  have refl : e.time.through e.time=true := by simp [Moment.through]
  rw [assign,Cession.change_iff]
  constructor
  · rintro ⟨_,_,_,l,_,b,q,_,k⟩
    simp [source,Cession.Trigger,paid,direct_iff,and_assoc] at b
    have a : 0<min s.retained (request p n s e) := q
    exact ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2,l,by omega,k⟩
  rintro ⟨ok,u,v,y,w,l,r,k⟩
  have a := (identity f).mp ok
  have h : Cession.Matches (prior f s) (source f p n s e).move := by
    simp [Cession.Matches,prior,source,a.1,Ne.symm a.2.1,a.2.2.1,Ne.symm a.2.2.2.1]
  refine ⟨⟨e.time,rfl,refl,refl⟩,refl,h,l,a.2.2.2.2.2.2.1,?_,?_,rfl,k⟩
  · simp [source,Cession.Trigger,ok,u,v,paid,direct_iff,y,w]
  change 0<min s.retained (request p n s e)
  omega

theorem sameIncident (f p n s e z) (h : assign f p n s e=some z) :
    f.original.b.source=f.cause.key := by
  have k := (identity f).mp ((passes ..).mp h).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,j⟩ := k
  exact j.1


theorem sameDamage (f p n s e z) (h : assign f p n s e=some z) :
    f.original.b.source=f.damage.event ∧ f.damage.event=f.cause.key ∧
    f.damage.bearer=victim f ∧ f.damage.currency=f.terms.currency ∧ f.sameLoss=true := by
  obtain ⟨k,_,l,_⟩ := (passes ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,src,ev,b,c⟩ := (identity f).mp k
  exact ⟨src.trans ev.symm,ev,b,c,l⟩

theorem keeps (f p n s e z) (h : assign f p n s e=some z) :
    z.acquired.b.units+z.prior.b.units=s.retained ∧ z.acquired.b.debtor=f.original.b.debtor ∧
    z.acquired.b.key=f.original.b.key ∧ z.acquired.b.creditor=provider f ∧
    z.acquired.terms=f.original.terms ∧ z.prior.b.creditor=f.original.b.creditor ∧
    z.source=e.uid ∧ z.atDate=e.time := by
  have a := ((passes ..).mp h).2.2.2.2.2.2.2
  have b := Cession.remains _ _ _ _ a (Nat.min_le_left _ _)
  exact ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2.1,b.2.2.2.2.2.1,a.2.2⟩

theorem proportion (f n s e z) (h : assign f .proportional n s e=some z) :
    z.acquired.b.units=min s.retained (min (n-s.recovery) e.what.units) := by
  have a := ((passes ..).mp h).2.2.2.2.2.2.2.2.1
  rw [a]; rfl
end Dogma.Indemnify.Title
