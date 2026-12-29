import Dogma.GuaranteePairedSpec
import Dogma.CessionBundle




set_option autoImplicit false
namespace Dogma.BareSecurity
open Cession (Right Move Bargain Event Share)




structure File where
  book : Guarantee.Match.Title.Spec.Record
  primary : Right
  route : Move

structure Sale where
  pact : Bargain
  permitted : Bool

inductive Request where
  | security (mainRetained : Evidence)
  | main (offer : Sale)
  | both (offer : Sale)







inductive Finding where
  | isolated | together | excepted | mainAlone
  | differentPair | noClause | consentRequired
  deriving Repr, DecidableEq

def paid (f : File) := volume f.book.secured.b f.route.date f.book.prior

def current (f : File) : Right :=
  let r := f.book.secured
  {r with b:={r.b with units:=r.b.units - paid f}}

def ready (f : File) :=
  f.book.known == Evidence.yes && Trace.ordered f.book.prior &&
  f.book.prior.all (fun e => e.time.earlier f.route.date && e.uid != f.route.id) &&
  f.primary == current f && Cession.sameRight f.primary f.route &&
  decide (0 < f.primary.b.units)




def Live (f : File) :=
  f.book.known = .yes ∧ Trace.Admissible f.book.prior ∧
  (∀ e ∈ f.book.prior, e.time.earlier f.route.date = true ∧ e.uid ≠ f.route.id) ∧
  (∃ n, Received f.book.secured.b f.route.date f.book.prior n ∧
    f.primary.b.units + n = f.book.secured.b.units ∧
    f.primary = {f.book.secured with b:={f.book.secured.b with units:=f.primary.b.units}}) ∧
  Cession.Matches f.primary f.route ∧ 0 < f.primary.b.units

theorem ready_iff (f : File) : ready f = true ↔ Live f := by
  simp only [ready, Bool.and_eq_true, beq_iff_eq, Trace.ordered_iff, List.all_eq_true,
    bne_iff_ne, Cession.matches_iff, decide_eq_true_eq, and_assoc, Live, ← received_iff]
  refine and_congr_right' (and_congr_right' (and_congr_right' ?_))
  constructor
  · rintro ⟨eq,m,h⟩
    have q : f.primary.b.units = f.book.secured.b.units - paid f :=
      congrArg (fun a : Right => a.b.units) eq
    refine ⟨⟨paid f,rfl,by omega,?_⟩,m,h⟩
    rw [q]
    exact eq
  · rintro ⟨⟨n,e,k,eq⟩,m,h⟩
    have p : paid f = n := e
    have q : f.book.secured.b.units - paid f = f.primary.b.units := by omega
    exact ⟨by unfold current; simp only [q]; exact eq,m,h⟩

theorem balance (f : File) (h : Live f) :
    f.primary.b.units + paid f = f.book.secured.b.units ∧
    f.primary.b.source = f.book.secured.b.source ∧
    f.primary.b.basis = f.book.secured.b.basis ∧
    f.primary.b.debtor = f.route.debtor ∧ f.primary.b.creditor = f.route.old ∧
    f.route.old ≠ f.route.next := by
  obtain ⟨_,_,_,⟨n,d,a,b⟩,⟨_,_,i,j,k,_⟩,_⟩ := h
  have t : paid f = n := (received_iff ..).mpr d
  have src := congrArg (fun r : Right => r.b.source) b
  have basis := congrArg (fun r : Right => r.b.basis) b
  exact ⟨by rw [t,a],src,basis,i,j,k⟩

def event (f : File) (s : Sale) : Event :=
  ⟨f.route,.agreement s.pact,some f.route.date⟩

def sold (f : File) (s : Sale) :=
  s.pact.quantity == f.primary.b.units &&
  (Cession.change f.primary (event f s) f.route.date s.permitted).isSome



def Sold (f : File) (s : Sale) :=
  s.pact.quantity = f.primary.b.units ∧
  ∃ z, Cession.Change f.primary (event f s) f.route.date s.permitted z ∧
    z.prior.b.units = 0 ∧ z.acquired.b = Cession.replace f.primary.b .creditor f.route.next

theorem whole (f : File) (s : Sale) (z : Share)
    (k : s.pact.quantity = f.primary.b.units)
    (h : Cession.Change f.primary (event f s) f.route.date s.permitted z) :
    z.prior.b.units = 0 ∧ z.acquired.b = Cession.replace f.primary.b .creditor f.route.next := by
  obtain ⟨_,_,_,_,_,_,_,_,sp⟩ := h
  rw [← (Cession.split_iff ..).mpr sp]
  simp [event,Cession.count,Cession.splitAt,Cession.replace,k]

theorem sold_iff (f : File) (s : Sale) : sold f s = true ↔ Sold f s := by
  simp only [sold,Bool.and_eq_true,beq_iff_eq,Option.isSome_iff_exists,Cession.change_iff,Sold]
  exact and_congr_right fun k => exists_congr fun z =>
    ⟨fun h => ⟨h,whole f s z k h⟩,And.left⟩

theorem agreement (f : File) (s : Sale) (h : Sold f s) :
    s.pact.fromParty = f.route.old ∧ s.pact.toParty = f.route.next ∧
    s.pact.willGive = true ∧ s.pact.willTake = true ∧ s.permitted = true ∧
    s.pact.quantity = f.primary.b.units := by
  obtain ⟨k,_,⟨_,_,_,_,_,t,_,p,_⟩,_⟩ := h
  change Cession.Trigger f.primary f.route (.agreement s.pact) at t
  exact ⟨t.1,t.2.1,t.2.2.1,t.2.2.2,p,k⟩




structure Facility where
  key : Key
  provider : Person
  holder : Person
  secured : Bond
  deriving Repr, DecidableEq

def access (b : Bond) (a : Facility) (p : Person) : Option (Key × Person) :=
  if b.creditor = p ∧ a.holder = p ∧ 0 < b.units ∧
      {a.secured with creditor:=p, units:=b.units} = b then some (a.key,a.provider)
  else none

def Bound (f : File) (a : Facility) :=
  a.secured = f.book.secured.b ∧ a.holder = f.route.old ∧
  a.key ≠ f.primary.b.key ∧ a.provider ≠ f.route.old ∧ a.provider ≠ f.route.next

def moved (f : File) (a : Facility) := {a with holder:=f.route.next}

def acquired (f : File) := Cession.replace f.primary.b .creditor f.route.next




theorem loss (f : File) (a : Facility) (h : Live f) (g : Bound f a) :
    access f.primary.b a f.route.old = some (a.key,a.provider) ∧
    (∀ p, access f.primary.b (moved f a) p = none) ∧
    access (acquired f) (moved f a) f.route.next = some (a.key,a.provider) ∧
    (acquired f).units + paid f = f.book.secured.b.units := by
  obtain ⟨sum,_,_,_,old,ne⟩ := balance f h
  obtain ⟨_,_,_,⟨_,_,_,eq⟩,_,pos⟩ := h
  have b : f.primary.b = {f.book.secured.b with units:=f.primary.b.units} :=
    congrArg Right.b eq
  have u : {a.secured with creditor:=f.route.old,units:=f.primary.b.units} = f.primary.b := by
    rw [g.1,←old]
    exact (congrArg (fun z : Bond => {z with creditor:=f.primary.b.creditor,units:=f.primary.b.units}) b).symm
  have v : {a.secured with creditor:=f.route.next,units:=f.primary.b.units} = acquired f :=
    by
      have eqv := congrArg (fun z : Bond => {z with creditor:=f.route.next}) u
      exact eqv
  refine ⟨if_pos ⟨old,g.2.1,pos,u⟩,?_,if_pos ⟨rfl,rfl,pos,v⟩,sum⟩
  intro p
  exact if_neg fun w => ne (old.symm.trans (w.1.trans w.2.1.symm))



def potential (b : Bond) (a : Facility) (p : Person) (limit funds : Nat) :=
  if (access b a p).isSome then min b.units (min limit funds) else 0

theorem strictLoss (f : File) (a : Facility) (h : Live f) (g : Bound f a) (cap cash : Nat) :
    potential f.primary.b (moved f a) f.route.old cap cash = 0 ∧
    (potential f.primary.b (moved f a) f.route.old cap cash <
      potential f.primary.b a f.route.old cap cash ↔ 0 < cap ∧ 0 < cash) ∧
    potential (acquired f) (moved f a) f.route.next cap cash =
      potential f.primary.b a f.route.old cap cash := by
  obtain ⟨b,c,d,_⟩ := loss f a h g
  have pos := h.2.2.2.2.2
  unfold potential
  rw [b,c,d]
  simp only [Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true, if_false, acquired, Cession.replace, true_and]
  simp [Nat.min_def]
  split <;> split <;> omega

end Dogma.BareSecurity
