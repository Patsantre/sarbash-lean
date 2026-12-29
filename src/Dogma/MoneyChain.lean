import Dogma.Carry
import Dogma.InterestLedger
import Dogma.CurrencyCases





set_option autoImplicit false
namespace Dogma.MoneyChain
open Destination Components

def contract (p : Payment) (i : Key) :=
  {Currency.base (.equivalent Currency.x {} {}) 10 p.whenPaid.day with
    key:=i, deal:=i, ticket:=p.id, debtor:=2, creditor:=1, time:=p.whenPaid}

def sheet (p : Payment) (i n : Nat) : Interest.File :=
  let c := {Interest.deal with bond:=Currency.owed (contract p i) n}
  {Interest.story c n with events:=[]}

def window : Interest.Window := ⟨39,40,40⟩
def missing : Interest.Schedule := fun _ => none

def post (p : Payment) (i capital charge : Nat) : Destination.Account :=
  let parts : Parts := ⟨10,charge,capital,0⟩
  let e : Entry := ⟨Currency.owed (contract p i) parts.total, 1, some 40,false⟩
  ⟨e,parts,none⟩

def invoice (p : Payment) (t : Currency.Table) (r i : Nat) := do
  let q ← Currency.quote .fields Currency.x p.whenPaid.day 10 {} {} t
  let raw ← Interest.fee Interest.standard (sheet p i q.2.2) window (.agreed r) missing
  let charge ← (Scale.mk 1 7).exact raw
  some (post p i q.2.2 charge)

def Invoice (p : Payment) (t : Currency.Table) (r i : Nat) (a : Destination.Account) :=
  ∃ k s n raw charge,
    Currency.Exchange .fields Currency.x p.whenPaid.day 10 {} {} t k s n ∧
    Interest.Payable Interest.standard (sheet p i n) window (.agreed r) missing raw ∧
    charge*7 = raw ∧ post p i n charge = a

theorem invoice_iff (p : Payment) (t : Currency.Table) (r i : Nat) (a : Destination.Account) :
    invoice p t r i = some a ↔ Invoice p t r i a := by
  simp only [invoice,Invoice,bind,Option.bind_eq_some,Option.some.injEq,
    ← Currency.quote_iff,← Interest.fee_iff,Scale.exact_iff,Nat.mul_one]
  constructor
  · rintro ⟨⟨k,s,n⟩,q,u,f,g,⟨_,m⟩,w⟩
    exact ⟨k,s,n,u,g,q,f,m,w⟩
  · rintro ⟨k,s,n,u,g,q,f,m,w⟩
    exact ⟨⟨k,s,n⟩,q,u,f,g,⟨by decide,m⟩,w⟩

abbrev View := Result × Parts × Parts

def statement (p : Payment) (t : Currency.Table) (r : Nat) (s : Signal) : Option View := do
  if p.whenPaid.day != 40 then none else
  let a ← invoice p t r 7
  let b ← invoice p t r 8
  let es := [a.debt,b.debt]
  let out := report {} p es s usual
  let x ← inAccount .fixedLast es {} p s usual a
  let y ← inAccount .fixedLast es {} p s usual b
  some (out,x,y)

def Agrees (p : Payment) (t : Currency.Table) (r : Nat) (s : Signal) (v : View) :=
  p.whenPaid.day = 40 ∧ ∃ a b, Invoice p t r 7 a ∧ Invoice p t r 8 b ∧
    let es := [a.debt,b.debt]
    PathOf {} usual es.length p es (select {} p es s usual) v.1 ∧
    Posted .fixedLast es v.1 a v.2.1 ∧ Posted .fixedLast es v.1 b v.2.2

theorem complete_iff (p : Payment) (t : Currency.Table) (r : Nat) (s : Signal) (v : View) :
    statement p t r s = some v ↔ Agrees p t r s v := by
  rcases v with ⟨o,x,y⟩
  by_cases h : p.whenPaid.day = 40
  · simp only [statement,Agrees,h,ne_eq,beq_self_eq_true,bne_self_eq_false,Bool.false_eq_true,
      if_false,true_and,bind,Option.bind_eq_some,Option.some.injEq,Prod.mk.injEq,
      ← invoice_iff,← whole_report,account_iff]
    constructor
    · rintro ⟨a,i,b,j,q,k,z,g,rfl,rfl,rfl⟩
      exact ⟨a,b,i,j,rfl,k,g⟩
    · rintro ⟨a,b,i,j,rfl,k,g⟩
      exact ⟨a,i,b,j,x,k,y,g,rfl,rfl,rfl⟩
  · simp [statement,h,Agrees]

theorem conserved (p : Payment) (t : Currency.Table) (r : Nat) (s : Signal) (v : View)
    (h : statement p t r s = some v) : spent v.1.rows + v.1.held = p.units := by
  obtain ⟨_,a,b,_,_,g,_,_⟩ := (complete_iff p t r s v).mp h
  rw [← (whole_report _ _ _ _ _ _).mpr g]
  exact (conservation _ _ _ _ _).1

end Dogma.MoneyChain
