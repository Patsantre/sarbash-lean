import Dogma.PromiseBill




set_option autoImplicit false
namespace Dogma.Personal.Volume.Bill
open Backing.Schedule (Plan file)
open Promise Promise.Receipts

structure Decree where
  plaintiff : Person
  respondent : Person
  deal : Deal
  origin : Key
  debt : Key
  currency : Key
  filed : Moment
  issued : Moment
  sums : Award
  deriving DecidableEq, Repr

def served (p : Plan) (j : Decree) (t : Moment) :=
  j.plaintiff==p.price.creditor && j.respondent==p.price.debtor && j.deal==p.price.deal &&
  j.origin==p.price.source && j.debt==p.price.key && j.currency==p.currency &&
  p.last.earlier j.filed && j.filed.earlier j.issued && j.issued.through t &&
  p.paid.all (fun y => y.time.earlier j.filed)



def origin (c : Cover) := {c with guaranty:={c.guaranty with covers:=all}}

def channel (p : Plan) (c : Cover) :=
  {p.price with key:=c.guaranty.id,debtor:=c.guaranty.surety}

def prior (p : Plan) (c : Cover) (t : Moment) :=
  volume (channel p c) t p.paid

def accepted (p : Plan) (c : Cover) (t : Moment) (e : Item Delivery) :=
  e.time.through t && (p.price.direct e ||
    ((channel p c).direct e && p.last.earlier e.time && c.signed.through e.time &&
      decide (c.guaranty.effectiveFrom≤e.time.day) && c.guaranty.activeOn e.time.day &&
      c.guaranty.covers .principal))

def book (p : Plan) (c : Cover) (t : Moment) :=
  p.paid.all (accepted p c t) && c.guaranty.id != p.goods.key &&
    c.spent==prior p c t && c.guaranty.totalPaymentLimit.all (fun n => decide (c.spent≤n))

def rest (p : Plan) (c : Cover) (t : Moment) :=
  remaining (file p) p.currency (volume p.price t p.paid + prior p c t)

theorem receipts (p c t) (g : book p c t=true) :
    Received (channel p c) t p.paid c.spent ∧
    (∀ n, c.guaranty.totalPaymentLimit=some n → c.spent≤n) ∧
    (∀ e ∈ p.paid, accepted p c t e=true) := by
  simp only [book,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at g
  obtain ⟨⟨⟨a,_⟩,eq⟩,u⟩ := g
  refine ⟨(received_iff ..).mp eq.symm,?_,a⟩
  intro n h
  simpa [h,Option.all] using u

theorem separate (p : Plan) (c : Cover) (e : Item Delivery) (h : c.guaranty.id≠p.price.key) :
    ¬ (p.price.direct e=true ∧ (channel p c).direct e=true) := by
  rintro ⟨a,b⟩
  exact h (((direct_iff ..).mp b).2.1.symm.trans ((direct_iff ..).mp a).2.1)

def admissible (p : Plan) (c : Cover) (j : Decree) (t : Moment) :=
  Backing.Schedule.order p t && book p c t && served p j t &&
  c.guaranty.id != p.price.key && c.guaranty.route==.solidary &&
  eligible (prepare (origin c) (rest p c t) t) && decide (0<(rest p c t).due)

def ruled (p : Plan) (c : Cover) (j : Decree) (t : Moment) (f : Findings) :=
  if admissible p c j t then
    some ((possible c.guaranty c.spent (rest p c t).due f).filter (fun r => r.award==j.sums))
  else none

theorem standing (p c j t) : admissible p c j t=true ↔
    Backing.Schedule.order p t=true ∧ book p c t=true ∧ served p j t=true ∧
    c.guaranty.id≠p.price.key ∧ c.guaranty.route=.solidary ∧
    Within (origin c) (rest p c t) t ∧ (0<(rest p c t).due) := by
  simp only [admissible,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,within_iff,decide_eq_true_eq,and_assoc]

theorem judgment (p c j t f r) : (∃ ys, ruled p c j t f=some ys ∧ r ∈ ys) ↔
    admissible p c j t=true ∧ f.law.allows r.law=true ∧ f.pact.allows r.pact=true ∧
    granted (toClaim (rest p c t).due f (r.law || r.pact))=r.award ∧
    charge c.guaranty c.spent (toClaim (rest p c t).due f (r.law || r.pact))=r.recoverable ∧
    r.award=j.sums := by
  cases r
  cases k : admissible p c j t <;> simp [ruled,k,List.mem_filter,bill,and_assoc]

theorem debtor (p c j t f r) (h : ∃ ys, ruled p c j t f=some ys ∧ r ∈ ys) :
    j.plaintiff=p.price.creditor ∧ j.respondent=p.price.debtor ∧
    (∃ n, Received p.price t p.paid n ∧ j.sums.price+n+c.spent=p.price.units) ∧
    r.recoverable ≤ gross j.sums ∧
    (c.guaranty.covers=all → c.guaranty.totalPaymentLimit=none → r.recoverable=gross j.sums) := by
  obtain ⟨k,_,_,a,b,e⟩ := (judgment ..).mp h
  obtain ⟨_,bk,u,_,_,_,v⟩ := (standing ..).mp k
  have u1 := (received_iff ..).mpr (receipts _ _ _ bk).1
  simp only [served,Bool.and_eq_true,beq_iff_eq,and_assoc] at u
  have eq := a.trans e
  have d := ((itemized ..).mp eq).1
  refine ⟨u.1,u.2.1,⟨_,(received_iff ..).mp rfl,?_⟩,?_⟩
  · rw [d]
    simp only [rest,remaining,Backing.Schedule.file,prior,u1] at v ⊢
    omega
  rw [← b,← eq]
  exact ⟨(size ..).1,(size ..).2.1⟩

theorem once (p c j t f r) (h : ∃ ys, ruled p c j t f=some ys ∧ r ∈ ys) :
    Received (channel p c) t p.paid c.spent ∧
    (∀ n, c.guaranty.totalPaymentLimit=some n → c.spent+r.recoverable≤n) ∧
    (∀ e, ¬ (p.price.direct e=true ∧ (channel p c).direct e=true)) := by
  obtain ⟨a,_,_,_,k,_⟩ := (judgment ..).mp h
  obtain ⟨_,e,_,i,_⟩ := (standing ..).mp a
  obtain ⟨m,u,_⟩ := receipts _ _ _ e
  refine ⟨m,?_,fun z => separate p c z i⟩
  intro n b
  rw [← k]
  have small := u n b
  have rule := (size c.guaranty c.spent (toClaim (rest p c t).due f (r.law || r.pact))).2.2 n b
  omega
end Dogma.Personal.Volume.Bill
