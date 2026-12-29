import Dogma.CessionBundleTrials
import Dogma.CessionMailTrials
set_option autoImplicit false
namespace Dogma.Cession.Sole



structure Reference where
  document : Deal
  seller : Person
  buyer : Person
  agreed : Bool
  accepted : Bool
  atDate : Moment
  id : Key
  amount : Option Nat
  deriving Repr, DecidableEq

def listFor (q : Reference) (xs : List Right) :=
  xs.filter (fun r => r.b.deal==q.document)

def unique (q : Reference) (xs : List Right) :=
  match listFor q xs with
  | [r] => some r
  | _ => none

theorem unique_iff (q xs r) : unique q xs=some r ↔ listFor q xs=[r] := by
  unfold unique
  cases listFor q xs with
  | nil => simp
  | cons y ys => cases ys <;> simp

def transfer (q : Reference) (r : Right) : Event :=
  ⟨⟨q.id,q.document,r.b.key,r.b.debtor,q.seller,q.buyer,q.atDate⟩,
    .agreement ⟨q.seller,q.buyer,q.agreed,q.accepted,q.amount.getD r.b.units⟩,some q.atDate⟩

def simple (r : Right) :=
  r.b.basis==.agreement && r.b.conduct==.doAct && r.terms.interestTerms==none &&
    r.terms.security==none && Foreign.money r.b.object

def give (q : Reference) (complete allowed : Bool) (xs : List Right) (t : Moment) :=
  (unique q xs).bind fun r =>
    if complete && simple r then change r (transfer q r) t allowed else none

theorem give_iff (q complete allowed xs t s) : give q complete allowed xs t=some s ↔
    ∃ r, listFor q xs=[r] ∧ complete=true ∧ r.b.basis=.agreement ∧ r.b.conduct=.doAct ∧
      r.terms.interestTerms=none ∧ r.terms.security=none ∧ (∃ c, r.b.object=.money c) ∧
      Change r (transfer q r) t allowed s := by
  simp only [give,Option.bind_eq_some,unique_iff]
  apply exists_congr
  intro r
  by_cases k : (complete && simple r)=true
  · rw [if_pos k,change_iff]
    simp [simple,Foreign.money_iff,and_assoc] at k
    simp only [k.1,k.2.1,k.2.2.1,k.2.2.2.1,k.2.2.2.2.1,k.2.2.2.2.2,true_and]
  · rw [if_neg k]
    simp [simple,Foreign.money_iff,and_assoc] at k
    apply iff_of_false (fun h => by cases h.2)
    rintro ⟨_,a,b,c,d,e,⟨coin,g⟩,_⟩
    exact k a b c d e coin g

theorem unnamed (q complete allowed xs t s)
    (silent : q.amount=none) (ok : give q complete allowed xs t=some s) :
    ∃ r, listFor q xs=[r] ∧ s.prior.b.units=0 ∧
      s.acquired.b={r.b with creditor:=q.buyer} ∧ s.acquired.terms=r.terms := by
  obtain ⟨r,g,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,b,_⟩ := (give_iff ..).mp ok
  refine ⟨r,g,?_⟩
  rw [a,b]
  simp [transfer,count,silent]

namespace Tests
open Cession.Trials
def loan (n : Nat) : Right := {claim n with terms:=⟨⟨20,1⟩,none,none⟩}
def q : Reference := ⟨17,3,6,true,true,⟨10,1⟩,12,none⟩
def book (n : Nat) (doc := q) (more := ([] : List Right)) (complete := true)
    (allowed := true) :=
  (give doc complete allowed (loan n::more) doc.atDate).map fun s =>
    (s.prior.b.units,s.acquired.b.units)

theorem anyLoan (n : Nat) (h : 0<n) :
    give q true true [loan n] q.atDate =
      some (splitAt (loan n) (transfer q (loan n)).move n) := by
  have u : unique q [loan n]=some (loan n) := rfl
  have d : q.atDate.through q.atDate=true := rfl
  simp only [give,u,Option.bind,show (true && simple (loan n))=true by rfl,if_true]
  rw [change_iff]
  refine ⟨⟨_,rfl,d,d⟩,d,⟨rfl,rfl,rfl,rfl,by change (3:Nat)≠6;decide,by change (2:Nat)≠6;decide,by change (3:Nat)≠2;decide⟩,h,rfl,
    ⟨rfl,rfl,rfl,rfl⟩,?_,rfl,?_⟩
  · exact Nat.lt_min.mpr ⟨h,h⟩
  · change Split (loan n) _ (min n n) _
    rw [Nat.min_self]
    exact (split_iff ..).mp rfl

theorem sample :
    book 101=some (0,101) ∧ book 101 {q with amount:=some 100}=some (1,100) ∧
    book 101 q [{loan 5 with b:={(loan 5).b with key:=8}}]=none ∧
    book 101 q [{loan 5 with b:={(loan 5).b with deal:=18,key:=8}}]=some (0,101) ∧
    book 101 {q with document:=18}=none ∧ book 101 {q with accepted:=false}=none ∧
    book 101 q [] false=none ∧ book 101 q [] true false=none ∧ book 0=none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Cession.Sole
