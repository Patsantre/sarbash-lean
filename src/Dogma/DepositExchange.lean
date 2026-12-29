import Dogma.DatedReturn
import Dogma.DepositActual




set_option autoImplicit false
namespace Dogma.Deposit.ExchangePlan
open Directions.Matter



inductive Terms where
  | sale (details : Sale)
  | act (condition : Key)
  deriving Repr, DecidableEq

def Terms.clause : Terms → Release
  | .sale s => .title s.land
  | .act k => .other k

def Terms.event : Terms → Move
  | .sale s => .title s.land
  | .act k => .satisfied k

structure Plan where
  file : File
  deposit : Contribution
  terms : Terms
  tape : Tape
  deriving Repr, DecidableEq

variable (x : Plan) (t : Moment)

def Plan.seen := part x.tape t

def Plan.ended : Bool :=
  match x.terms with
  | .sale s => left x.file x.tape t s
  | .act _ => false

def Exited : Prop :=
  match x.terms with
  | .sale s => Left x.file x.tape t s
  | .act _ => False

theorem ended_iff : x.ended t = true ↔ Exited x t := by
  unfold Plan.ended Exited
  cases x.terms <;> simp [left_iff]

def concordant : Bool :=
  match x.terms with
  | .sale s => sameSale x.file s && distinctTime x.deposit x.tape t s &&
      EventKeys.distinct (currentKeys x.deposit x.tape t s)
  | .act k => release x.file == .other k

def Concordant : Prop :=
  match x.terms with
  | .sale s => sameSale x.file s = true ∧ Separate x.deposit x.tape t s ∧
      EventKeys.Unique (currentKeys x.deposit x.tape t s)
  | .act k => release x.file = .other k

theorem concordant_iff : concordant x t = true ↔ Concordant x t := by
  unfold concordant Concordant
  cases x.terms <;> simp [distinctTime_iff,EventKeys.distinct_iff,and_assoc]

def sound := compulsory x.file && effect x.file x.deposit t &&
  valid x.file x.deposit (x.seen t) && concordant x t

def Facts := Mandatory x.file ∧ InHands x.file x.deposit ∧
  x.deposit.receipt.time.through t = true ∧ Valid x.file x.deposit (x.seen t) ∧ Concordant x t

theorem sound_iff : sound x t = true ↔ Facts x t := by
  simp only [sound,Bool.and_eq_true,compulsory_iff,effect_iff,valid_iff,concordant_iff,
    Facts,Effective,and_assoc]
  exact ⟨fun ⟨m,_,r⟩ => ⟨m,r⟩,fun ⟨m,r⟩ => ⟨m,.inr m,r⟩⟩

theorem common (h : Facts x t) :
    x.file.office.kind = .notary ∧ 0 < x.file.debt.units ∧
    ((∃ c, x.file.debt.object = .money c) ∨
     ∃ k, x.file.debt.object = .right k ∧ x.file.security = some k) ∧
    ∃ p, x.file.pact = some p ∧ Agreed x.file p ∧ p.trigger = x.terms.clause := by
  obtain ⟨b,o,n,p,u,a⟩ := h.1
  refine ⟨n,b.2.2.1,(money_or_paper _).mp o,p,u,a,?_⟩
  rw [← duties _ _ u h.1]
  have c := h.2.2.2.2
  unfold Concordant at c
  cases v : x.terms <;> simp only [v,Terms.clause] at c ⊢
  · exact ((sameSale_iff ..).mp c.1).2.1
  · exact c


def Met (c : Terms) (ys : Tape) := ∃ e ∈ ys, e.what.move = c.event

theorem condition (h : Facts x t) (ys : Tape) :
    permits x.file ys = true ↔ Met x.terms ys := by
  obtain ⟨_,_,_,p,u,_,a⟩ := common x t h
  simp only [permits,duties _ _ u h.1,a,Met]
  cases x.terms <;> simp [Terms.clause,Terms.event,has_iff]

theorem counterparty (h : Facts x t) (e : Step) (m : e ∈ x.seen t)
    (a : e.what.move = x.terms.event) :
    e.deal = x.file.debt.deal ∧ e.what.account = x.deposit.receipt.uid ∧
    e.what.debt = x.file.debt.key ∧
    (e.what.byParty,e.what.towards) = (x.file.debt.creditor,x.file.debt.debtor) := by
  obtain ⟨_,d,b,k,_,j,_⟩ := h.2.2.2.1.2 e m
  refine ⟨d,b,k,?_⟩
  rw [a] at j
  cases c : x.terms <;> simpa [c,Terms.event,route] using j


def observed : Tape → Option Phase
  | [] => some .held
  | [e] => match e.what.move with
    | .paid k _ _ => some (.out k)
    | _ => none
  | _ => none

def observe : Option Phase :=
  if sound x t then observed (payments (x.seen t)) else none

def Paid (k : Payee) (e : Step) :=
  e ∈ x.seen t ∧ payments (x.seen t) = [e] ∧
  e.what.move = .paid k x.file.debt.object x.file.debt.units ∧
  e.what.account = x.deposit.receipt.uid ∧
  (e.what.byParty,e.what.towards) = (x.file.office.who,Payee.who x.file k)

theorem full_payment (h : Facts x t) (k : Payee) (e : Step) (o : Object) (n : Nat)
    (one : payments (x.seen t) = [e]) (pay : e.what.move = .paid k o n) :
    Paid x t k e := by
  have m := (List.mem_filter.mp (show e ∈ payments (x.seen t) by simp [one])).1
  obtain ⟨_,_,account,_,_,who,what⟩ := h.2.2.2.1.2 e m
  simp only [pay,route] at who what
  exact ⟨m,one,by rw [pay,what.1,what.2],account,who⟩

theorem held_iff : observe x t = some .held ↔ Facts x t ∧ payments (x.seen t) = [] := by
  have aux (ys : Tape) : observed ys = some .held ↔ ys = [] := by
    match ys with
    | [] => simp [observed]
    | [e] => cases g : e.what.move <;> simp [observed,g]
    | _ :: _ :: _ => simp [observed]
  rw [← sound_iff]
  cases g : sound x t <;> simp [observe,g,aux]

theorem observed_iff (k : Payee) :
    observe x t = some (.out k) ↔ Facts x t ∧ ∃ e, Paid x t k e := by
  have aux (ys : Tape) : observed ys = some (.out k) ↔
      ∃ e, ys = [e] ∧ ∃ o n, e.what.move = .paid k o n := by
    match ys with
    | [] => simp [observed]
    | [e] => cases g : e.what.move <;> simp [observed,g]
    | _ :: _ :: _ => simp [observed]
  unfold observe
  constructor
  · split
    · rename_i g
      intro a
      obtain ⟨e,m,o,n,u⟩ := (aux _).mp a
      have h := (sound_iff ..).mp g
      exact ⟨h,e,full_payment x t h k e o n m u⟩
    · intro a; cases a
  · rintro ⟨h,e,_,one,p,_⟩
    rw [if_pos ((sound_iff ..).mpr h)]
    exact (aux _).mpr ⟨e,one,_,_,p⟩

theorem two_entries (a b : Step) (rest : Tape)
    (h : payments (x.seen t) = a :: b :: rest) : observe x t = none := by
  simp [observe,h,observed]


theorem keeps_payee (u : Moment) (k j : Payee)
    (a : observe x t = some (.out k)) (b : observe x u = some (.out j))
    (le : t.through u = true) : k = j := by
  obtain ⟨_,e,mem,_,pay,_⟩ := (observed_iff ..).mp a
  obtain ⟨_,d,_,one,p,_⟩ := (observed_iff ..).mp b
  obtain ⟨m,w⟩ := (part_iff ..).mp mem
  have q : e.time.through u = true := by
    simp only [Moment.through_iff] at w le ⊢
    omega
  have z : e ∈ payments (x.seen u) :=
    List.mem_filter.mpr ⟨(part_iff ..).mpr ⟨m,q⟩,by simp [pay,withdrawal]⟩
  simp [one] at z
  subst d
  rw [pay] at p
  exact (Move.paid.inj p).1

theorem no_double (u : Moment) (k j : Payee)
    (a : observe x t = some (.out k)) (b : observe x u = some (.out j)) : k = j := by
  rcases Moment.total t u with l|rfl|l
  · exact keeps_payee x t u k j a b (by simp [Moment.through,l])
  · exact keeps_payee x t t k j a b (by simp [Moment.through])
  · exact (keeps_payee x u t j k b a (by simp [Moment.through,l])).symm

end Dogma.Deposit.ExchangePlan
