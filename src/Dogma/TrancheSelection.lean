import Dogma.TranchePublic
set_option autoImplicit false
namespace Dogma.Repeat.Slice
open Life Life.Ledger Revision Integrated Common

inductive Selection where
  | any
  | ordered
  | specified (total final : Nat)
  deriving Repr, DecidableEq

def candidate (s : Selection) (a : Finding) :=
  match s with
  | .any => some a.high
  | .ordered => some a.ordered
  | .specified n k => witness a.ledger n k

def acceptable (x : Example) :=
  match x.state with
  | .fits _ => true
  | _ => false

def choose (s : Selection) (a : Finding) :=
  (candidate s a).bind fun x => if acceptable x then some x else none

def Wanted (s : Selection) (a : Finding) (x : Example) :=
  Calculated a.ledger x ∧ a.ledger.repeated≤x.securedMoney ∧
  match s with
  | .any => True
  | .ordered => x=a.ordered
  | .specified n k => x.securedMoney=n ∧ x.last.1=k

theorem canPay (t x) (h : Calculated t x) :
    acceptable x=true ↔ t.repeated≤x.securedMoney := by
  obtain ⟨_,⟨_,_,_,p,_⟩,e⟩ := h
  rw [acceptable,e,checkMoney,if_neg (Nat.ne_of_gt p)]
  by_cases q : x.securedMoney<t.repeated <;> simp [q] <;> omega

theorem picked (s a x) :
    choose s a=some x ↔ candidate s a=some x ∧ acceptable x=true := by
  cases k : candidate s a with
  | none => simp [choose,k]
  | some v => cases q : acceptable v <;> simp [choose,k,q] <;> intro h <;> simpa [←h] using q

theorem chosen (t : Table) (o s x) (h : Valid t.total)
    (r : choose s (inspect o t)=some x) : Wanted s (inspect o t) x := by
  obtain ⟨c,good⟩ := (picked ..).mp r
  cases s with
  | any =>
    cases Option.some.inj c
    have k := (endpoints _ h).2
    exact ⟨k,(canPay _ _ k).mp good,trivial⟩
  | ordered =>
    cases Option.some.inj c
    have k := (checkOrder _ o h).mpr (by
      change acceptable (byOrder t o)=true at good
      intro n; simp [acceptable,n] at good)
    exact ⟨k,(canPay _ _ k).mp good,rfl⟩
  | specified n k =>
    obtain ⟨spec,y,z⟩ := explains t n k x c
    exact ⟨spec,(canPay _ _ spec).mp good,y,z⟩

theorem someSchedule (t : Table) (o s) (h : Valid t.total) :
    (∃ x, choose s (inspect o t)=some x) ↔ ∃ x, Wanted s (inspect o t) x := by
  constructor
  · exact fun ⟨x,hx⟩ => ⟨x,chosen t o s _ h hx⟩
  rintro ⟨x,hx,ok,rule⟩
  change Calculated t x at hx
  change t.repeated≤x.securedMoney at ok
  have bound : Assigned t.total x.securedMoney x.last.1 :=
    (rows_iff ..).mp ⟨_,hx.2.1⟩
  cases s with
  | any =>
    have large : t.repeated≤(high t).securedMoney :=
      Nat.le_trans ok ((exact_iff ..).mp bound).2.1
    exact ⟨_,(picked ..).mpr ⟨rfl,(canPay _ _ (endpoints _ h).2).mpr large⟩⟩
  | ordered =>
    change x=byOrder t o at rule
    subst x
    exact ⟨_,(picked ..).mpr ⟨rfl,(canPay _ _ hx).mpr ok⟩⟩
  | specified n k =>
    obtain ⟨rfl,rfl⟩ := rule
    have sample : witness t x.securedMoney x.last.1=some (model t x.securedMoney x.last.1) :=
      (model_iff ..).mpr ⟨bound,rfl⟩
    have spec := (explains _ _ _ _ sample).1
    exact ⟨_,(picked ..).mpr ⟨sample,(canPay _ _ spec).mpr ok⟩⟩

theorem sameParty (z f d t) (ok : Records z f d t) :
    ∀ l ∈ z.answer.principal.book.entries, ∀ x a r, l.event.fact≠.agreed x a r := by
  obtain ⟨_,_,_,_,_,_,fits,_⟩ := ok
  exact sameThroughEnd _ _ _ _ fits
end Dogma.Repeat.Slice
