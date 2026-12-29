import Dogma.RiskSale



set_option autoImplicit false
namespace Dogma.Indemnify.Sale.Document

structure Instrument where
  source : Key
  contract : Deal
  deed : Record
  clause : Agreement
  proven : Evidence
  deriving DecidableEq, Repr

def matchesSale (i : Instrument) (c : Case) :=
  i.proven==Evidence.yes && c.base.basis==Ground.agreement &&
    c.base.source==i.source && c.base.deal==i.contract && c.base.key==c.terms.main &&
    c.terms.contract==i.contract && c.terms.duty != c.terms.main &&
    c.sale==i.deed && c.terms==i.clause && history c

theorem origin (i c) : matchesSale i c=true ↔
    i.proven=.yes ∧ c.base.basis=.agreement ∧ c.base.source=i.source ∧
    c.base.deal=i.contract ∧ c.base.key=c.terms.main ∧ c.terms.contract=i.contract ∧
    c.terms.duty≠c.terms.main ∧ c.sale=i.deed ∧ c.terms=i.clause ∧ history c=true := by
  simp [matchesSale,and_assoc]

structure Ledger where
  granted : Nat
  used : Nat
  remains : Nat
  surplus : Nat
  deriving DecidableEq, Repr

def account (paid n : Nat) : Ledger := ⟨n,min paid n,n-paid,paid-n⟩
theorem balance (paid n : Nat) :
    (account paid n).used+(account paid n).remains=n ∧
    (account paid n).used+(account paid n).surplus=paid ∧
    ((account paid n).surplus=0 ∨ (account paid n).remains=0) := by
  simp only [account]
  omega



def confirmed (w : Window) (c : Case) (xs : List (Item Delivery)) :=
  w.cut.through w.seen && Trace.ordered xs &&
    xs.all fun e => e.time.inside c.loss.since w.cut && (obligation c.terms 0).direct e

def recorded (w c xs) :=
  if confirmed w c xs then some (volume (obligation c.terms 0) w.cut xs) else none
theorem booked (w c xs n) : recorded w c xs=some n ↔
    w.cut.through w.seen=true ∧ Trace.Admissible xs ∧
    (∀ e ∈ xs, c.loss.since.through e.time=true ∧ e.time.through w.cut=true ∧
       Qualifies (obligation c.terms 0) e) ∧ Received (obligation c.terms 0) w.cut xs n := by
  simp [recorded,confirmed,Trace.ordered_iff,Defects.if_result,List.all_eq_true,
    Moment.inside, direct_iff,received_iff,and_assoc]

def run (i : Instrument) (w : Window) (c : Case) (q : Option Quote)
    (d : Option Survival.Resolution) (x : Survival.Exception) (xs : List (Item Delivery)) :=
  if matchesSale i c then
    (recorded w c xs).map fun paid =>
      (paid,(award w c q d x).map fun r => (r.1,r.2.map (account paid)))
  else none

theorem computed (i w c q d x xs paid rows) :
    run i w c q d x xs=some (paid,rows) ↔ matchesSale i c=true ∧
      recorded w c xs=some paid ∧
      rows=(award w c q d x).map (fun r => (r.1,r.2.map (account paid))) := by
  cases e : matchesSale i c <;> cases p : recorded w c xs <;>
    simp [run,e,p]
  rintro rfl
  exact eq_comm

theorem entries (i w c q d x xs paid rows) (h : run i w c q d x xs=some (paid,rows)) (k l) :
    (k,l) ∈ rows ↔ k ∈ Survival.states c.terms w d ∧
      l=(if Survival.effect x k then amount w c q else some 0).map (account paid) := by
  obtain ⟨_,_,rfl⟩ := (computed ..).mp h
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨k,n⟩,m,rfl,rfl⟩
    obtain ⟨r,rfl⟩ := (byStatus ..).mp m
    exact ⟨r,rfl⟩
  rintro ⟨r,rfl⟩
  exact ⟨(k,_),(byStatus ..).mpr ⟨r,rfl⟩,rfl,rfl⟩
end Dogma.Indemnify.Sale.Document
