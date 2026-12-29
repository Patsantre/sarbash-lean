import Dogma.EndAgreement
set_option autoImplicit false
namespace Dogma.EndScope



theorem oneClause (a u) :
    named a u = true ↔ ∃ w, clauses a u = [((u.debt,u.units),w)] := by
  simp only [named,decide_eq_true_eq]
  cases clauses a u with
  | nil => simp
  | cons c cs =>
    rcases c with ⟨p,v⟩
    cases cs <;> simp

theorem sameSubject (a u v t s n m)
    (h : targets a u t=some n) (k : targets a v s=some m)
    (i : u.debt.bond.key=v.debt.bond.key) (j : u.debt.bond.deal=v.debt.bond.deal) :
    u.debt=v.debt ∧ u.units=v.units ∧ n=m := by
  obtain ⟨p,_,_,_,_,_,_,hp⟩ := (targets_iff ..).mp h
  obtain ⟨q,_,_,_,_,_,_,hq⟩ := (targets_iff ..).mp k
  obtain ⟨x,hx⟩ := (oneClause ..).mp p
  obtain ⟨y,hy⟩ := (oneClause ..).mp q
  have e : clauses a u = clauses a v := by simp only [clauses,i,j]
  rw [hx,hy] at e
  simp only [List.cons.injEq,Prod.mk.injEq,and_true] at e
  obtain ⟨⟨d,l⟩,_⟩ := e
  rw [d,l] at hp
  exact ⟨d,l,by omega⟩

theorem closedEffect (a u t c) (h : targets a u t=none) :
    agreedEffect a u t c=effect c false := by
  simp [agreedEffect,h,effect,sources]

namespace AgreementTests

def other := {cash with debt:=contract 777 6 true}
def altered (b : Bond) := {cash with debt:={cash.debt with bond:=b}}
def lastTwo := {delivery with units:=⟨1,3⟩}
def time : Moment := ⟨12,0⟩
def fixed := {pact with subjects:=[line cash (some true),line delivery]}

theorem misses :
    targets pact other time=none ∧ targets pact cash ⟨11,9⟩=none ∧
    targets pact (altered {cash.debt.bond with units:=7}) time=none ∧
    targets pact (altered {cash.debt.bond with object:=.thing 1}) time=none ∧
    targets pact (altered {cash.debt.bond with debtor:=20,creditor:=10}) time=none ∧
    targets pact (altered {cash.debt.bond with source:=77}) time=none ∧
    targets pact (altered {cash.debt.bond with deal:=77}) time=none ∧
    targets pact lastTwo time=none ∧
    targets {pact with subjects:=[line delivery,line lastTwo]} delivery time=none ∧
    targets {pact with subjects:=[line cash,line cash]} cash time=none ∧
    targets {pact with subjects:=[]} cash time=none ∧
    targets fixed delivery time=some 1 ∧
    agreedEffect fixed cash time {}=.yes ∧ agreedEffect fixed delivery time {}=.unknown ∧
    agreedEffect fixed delivery time {terms:=some true}=.unknown ∧
    agreedEffect fixed other time {statute:=some false}=.no ∧
    agreedEffect fixed cash time {statute:=some false}=.conflict ∧
    agreedEffect {fixed with byQ:=false} cash time {}=.unknown := by
  repeat' first | apply And.intro | rfl
end AgreementTests
end Dogma.EndScope
