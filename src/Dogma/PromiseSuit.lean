import Dogma.PromiseLedger
import Dogma.Performance




set_option autoImplicit false
namespace Dogma.Personal.Routes.Tape
open Promise

structure Writ where
  claimant : Person
  respondent : Person
  account : Key
  currency : Key
  sum : Nat
  deriving DecidableEq, Repr

inductive Action where
  | askMain (d : Writ)
  | askBail (p : Writ)
  | together (d p : Writ)
  | onMain (d : Delivery)
  | onBail (p : Delivery)
  deriving DecidableEq, Repr

def entry : Action → Event
  | .askMain d => .main d.sum
  | .askBail p => .guarantor p.sum
  | .together d p => .suit d.sum p.sum
  | .onMain d => .borrowerPaid d.units
  | .onBail p => .suretyPaid p.units



private def side (x : DebtBalance) (r : Suit) : Bond :=
  {x.principal with key:=r.instrument,debtor:=r.p,creditor:=r.k,units:=r.qty,object:=r.asset}

def headed (b : Bond) (d : Writ) :=
  d.claimant==b.creditor && d.respondent==b.debtor &&
  d.account==b.key && b.object==.money d.currency

def addressed (x : DebtBalance) (r : Suit) (e : Item Action) :=
  let b := x.principal
  let s := side x r
  match e.what with
  | .askMain d => headed b d
  | .askBail p => headed s p
  | .together d p => headed b d && headed s p
  | .onMain d => b.direct ⟨e.uid,e.deal,e.time,d⟩
  | .onBail p => s.direct ⟨e.uid,e.deal,e.time,p⟩

def valid (c : Cover) (x : DebtBalance) (r : Suit) (a : Moment) (e : Item Action) :=
  e.deal==x.principal.deal && a.earlier e.time &&
  c.guaranty.activeOn e.time.day && addressed x r e

def window (t : Moment) (xs : List (Item Action)) := xs.filter fun e => e.time.through t
def posted (t xs) := (window t xs).map fun e => entry e.what
def start (x : DebtBalance) (r : Suit) : Balance := ⟨⟨x.due,r.qty⟩,0,0⟩

def go (c : Cover) (x : DebtBalance) (a t : Moment) (xs : List (Item Action)) : Option Balance := do
  let r ← recover c x a
  let es := window t xs
  if c.guaranty.route == .solidary && x.component==.principal &&
    r.instrument != x.principal.key && a.through t &&
    Trace.ordered es && es.all (valid c x r a) then
      applyAll (start x r) (posted t xs)
  else none

theorem permitted (c x a t xs w) : go c x a t xs=some w ↔
    ∃ r, recover c x a=some r ∧ c.guaranty.route=.solidary ∧ x.component=.principal ∧
      r.instrument≠x.principal.key ∧ a.through t=true ∧ Trace.Admissible (window t xs) ∧
      (∀ e ∈ window t xs, valid c x r a e=true) ∧ Course (start x r) (posted t xs) w := by
  have test (p : Bool) (y : Option Balance) : (if p then y else none)=some w ↔ p=true ∧ y=some w := by cases p <;> simp
  simp only [go,bind,Option.bind_eq_some,test,Bool.and_eq_true,
    beq_iff_eq,bne_iff_ne,Trace.ordered_iff,List.all_eq_true,course,and_assoc]

theorem different (c x a t xs w) (h : go c x a t xs=some w) :
    ∃ r, recover c x a=some r ∧ r.p≠x.principal.debtor ∧ r.k=x.principal.creditor ∧
      r.instrument≠x.principal.key ∧
      ∀ e ∈ window t xs, ∀ p, e.what=.onBail p →
        p.forKey=r.instrument ∧ p.giver=r.p ∧ p.recipient=r.k ∧
        p.object=.money x.currency ∧ 0<p.units := by
  obtain ⟨r,u,_,_,k,_,_,all,_⟩ := (permitted ..).mp h
  obtain ⟨f,_,rfl⟩ := (recover_iff ..).mp u
  obtain ⟨g,_,_,_,_,b,_,_,_,d,l,_⟩ := f
  refine ⟨_,u,?_,?_,k,?_⟩
  · simp only [b,d];exact Ne.symm g.1
  · simp only [b,l]
  intro e he p ep
  have v := all e he
  simp only [valid,Bool.and_eq_true,addressed,ep,side,Bond.direct,
    beq_iff_eq,decide_eq_true_eq] at v
  exact ⟨v.2.1.1.1.1.2,v.2.1.1.1.2,v.2.1.1.2,v.2.1.2,v.2.2⟩

theorem once (c x a t xs w) (h : go c x a t xs=some w) :
    w.debt.face + incoming (posted t xs) = x.due+w.excessD+w.excessP ∧
    w.debt.free + under (posted t xs) = amount (prepare c x a) x.due+w.excessP ∧
    w.debt.face ≤ x.due ∧ w.debt.free ≤ amount (prepare c x a) x.due := by
  obtain ⟨r,u,_,_,_,_,_,_,cs⟩ := (permitted ..).mp h
  obtain ⟨_,_,rfl⟩ := (recover_iff ..).mp u
  simpa only [start,Nat.add_zero] using noDouble _ _ _ ((course ..).mpr cs)

end Dogma.Personal.Routes.Tape
