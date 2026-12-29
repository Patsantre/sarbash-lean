import Dogma.CessionAuthority
import Dogma.ExchangeCosts
set_option autoImplicit false
namespace Dogma.Cession.Priority.Power
open Exchange (File Entries)
open Warranty (Concern)

def loss (a b : File) (t : Moment) (ps : Entries) (v : Return.Test) :=
  Return.claim b.m ⟨b.m,.prior a.m,[],true,true⟩ v .entire
    (Exchange.paid b t ps) b.right.b.units b.right.b.units t.day t.day
    [issue b (.prior a.m),issue b .authority] []

structure Answer where
  holder : Person
  applicant : Person
  target : Person
  grounds : List Warranty.Classification.Request
  recovery : Return.Result
  deriving DecidableEq, Repr

def money (b : File) (t : Moment) (ps : Entries) :=
  Exchange.valid b t ps && (Exchange.denomination b).isSome

def answer (x y : File) (t : Moment) (ps : Entries) (v : Return.Test) := do
  let (a,b) ← choose x y t
  guard (money a t [] && money b t ps && ps.all (fun p => p.uid != a.m.id))
  return Answer.mk a.m.next b.m.next b.m.old (claims a b t) (loss a b t ps v)

theorem gate (x y t ps v z) : answer x y t ps v=some z ↔
    ∃ a b, choose x y t=some (a,b) ∧ Exchange.valid a t []=true ∧
      (Exchange.denomination a).isSome=true ∧ Exchange.valid b t ps=true ∧
      (Exchange.denomination b).isSome=true ∧ (∀ p∈ps, p.uid≠a.m.id) ∧
      z=⟨a.m.next,b.m.next,b.m.old,claims a b t,loss a b t ps v⟩ := by
  cases h : choose x y t with
  | none => simp [answer,h]
  | some pair =>
    obtain ⟨a,b⟩ := pair
    simp [answer,h,money,guard,List.all_eq_true,and_assoc]
    intros
    exact eq_comm



theorem bothPrices {x y t ps v z} (h : answer x y t ps v=some z) :
    ∃ a b, choose x y t=some (a,b) ∧
      (∃ k n d, a.offer=.sale k n d ∧ 0<n ∧ a.m.date.through d=true) ∧
      (∃ k n d, b.offer=.sale k n d ∧ 0<n ∧ b.m.date.through d=true) := by
  have g (f : File) (s : Entries) (p : Exchange.valid f t s=true)
      (q : (Exchange.denomination f).isSome=true) :
      ∃ k n d, f.offer=.sale k n d ∧ 0<n ∧ f.m.date.through d=true := by
    cases i : f.offer <;> simp [Exchange.denomination,i] at q ⊢
    simp [Exchange.valid,Exchange.term,i,Exchange.entries_iff,Exchange.obligation] at p
    exact ⟨_,_,_,⟨rfl,rfl,rfl⟩,p.2.1,p.2.2.1⟩
  obtain ⟨a,b,sel,p,q,k,l,_⟩ := (gate ..).mp h
  exact ⟨a,b,sel,g a [] p q,g b ps k l⟩

theorem single {x y t ps v z r d} (h : answer x y t ps v=some z)
    (k : z.recovery=.due r d) :
    ∃ a b, choose x y t=some (a,b) ∧ z.holder=a.m.next ∧
      z.applicant=b.m.next ∧ z.target=b.m.old ∧ z.grounds.length=2 ∧
      r=Exchange.paid b t ps ∧ d=0 := by
  obtain ⟨a,b,sel,_,_,_,_,_,rfl⟩ := (gate ..).mp h
  change loss a b t ps v=.due r d at k
  have p := Return.fullReturn _ _ _ _ _ _ _ _ _ _ _ _ k
  have g := (Return.due_iff ..).mp k
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,l⟩ := g
  exact ⟨a,b,sel,rfl,rfl,rfl,by simp [twoReasons sel],p,by simpa [Return.sum] using l⟩
end Dogma.Cession.Priority.Power
