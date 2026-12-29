import Dogma.JoinedMutual
set_option autoImplicit false
namespace Dogma.Joined
open Offset



def debit (allowed : Bool) (left counter limit : Nat) :=
  if allowed then min (min left counter) limit else 0

def Extent (permitted : Prop) (left counter limit value : Nat) :=
  (permitted ∧ value≤left ∧ value≤counter ∧ value≤limit ∧
    (value=left ∨ value=counter ∨ value=limit)) ∨ (¬permitted ∧ value=0)

theorem extent (allowed : Bool) (left counter limit n : Nat) (permitted : Prop)
    (test : allowed=true ↔ permitted) :
    debit allowed left counter limit=n ↔ Extent permitted left counter limit n := by
  rw [←test]
  cases allowed
  · simp [debit,Extent,eq_comm]
  · simp only [debit,Extent,ite_true,true_and,not_true_eq_false,false_and,or_false]
    constructor
    · intro h
      have small := Nat.min_le_left (min left counter) limit
      have big := Nat.min_le_right (min left counter) limit
      have a := Nat.min_le_left left counter
      have b := Nat.min_le_right left counter
      rw [Nat.min_def,Nat.min_def] at h
      repeat' first | split at h | omega
    · intro h
      rw [Nat.min_def,Nat.min_def]
      repeat' first | split | omega

theorem account (allowed : Bool) (left counter cost limit : Nat) :
    let a := debit allowed left counter limit
    let start := Bal.mk left counter cost 0
    let result := Bal.mk (left-a) (counter-a) cost a
    (allowed=true ∧ 0<a ↔ close start limit=some result) ∧
    a≤left ∧ a≤counter ∧ a≤limit ∧ (0<a → allowed=true ∧ (a=left ∨ a=counter ∨ a=limit)) := by
  dsimp only
  have q := (extent allowed left counter limit (debit allowed left counter limit)
    (allowed=true) Iff.rfl).mp rfl
  rw [consume_iff]
  simp only [Consumed]
  rcases q with ⟨k,g,j,y,x⟩|⟨k,u⟩
  · refine ⟨⟨fun h => ⟨debit allowed left counter limit,?_⟩,?_⟩,g,j,y,fun _ => ⟨k,x⟩⟩
    · exact ⟨h.2,y,Nat.sub_add_cancel g,Nat.sub_add_cancel j,trivial,(Nat.zero_add _).symm,by omega⟩
    · rintro ⟨w,t,_,_,_,_,e,_⟩
      rw [Nat.zero_add] at e
      exact ⟨k,e.symm ▸ t⟩
  · refine ⟨⟨fun h => False.elim (k h.1),?_⟩,by omega⟩
    rintro ⟨w,h⟩;omega

namespace Events

def afterCash (f : Events) := f.residual.acquired.b.units
def amount (f : Events) (p : Plan) (n : Item Statement) :=
  debit (f.canPost p n f.testAt) f.afterCash f.other.amount n.what.amount
def possible (f : Events) (p : Plan) := f.amount p (f.proposed p)
def actual (f : Events) (p : Plan) := f.amount p f.letter

def Reduction (f : Events) (p : Plan) (n : Item Statement) (z : Nat) :=
  Extent (f.Permitted p n f.testAt) (f.principal.amount-f.paid)
    f.other.amount n.what.amount z

theorem reduced (f : Events) (h : f.Admissible) (p : Plan) (n : Item Statement) (z : Nat) :
    f.amount p n=z ↔ f.Reduction p n z := by
  have a : f.afterCash+f.paid=f.principal.amount := f.residual_face.1
  have b : f.principal.amount-f.paid=f.afterCash := by omega
  unfold Reduction
  rw [b]
  exact extent _ _ _ _ _ _ (f.canPost_iff h p n f.testAt (f.testDate h))

theorem debitLimit (f : Events) (p : Plan) (n : Item Statement) :
    f.amount p n≤f.afterCash ∧ f.amount p n≤f.other.amount ∧ f.amount p n≤n.what.amount ∧
    (0<f.amount p n → f.canPost p n f.testAt=true ∧
      (f.amount p n=f.afterCash ∨ f.amount p n=f.other.amount ∨ f.amount p n=n.what.amount)) :=
  (account (f.canPost p n f.testAt) f.afterCash f.other.amount f.paid n.what.amount).2

theorem posted (f : Events) (h : f.Admissible) (p : Plan) :
    0<f.actual p ↔ f.Permitted p f.letter f.testAt ∧
    Offset.Consumed ⟨f.afterCash,f.other.amount,f.paid,0⟩
      ⟨f.afterCash-f.actual p,f.other.amount-f.actual p,f.paid,f.actual p⟩ f.letter.what.amount := by
  rw [←f.canPost_iff h p _ _ (f.testDate h),←consume_iff,actual,amount,
    ←(account (f.canPost p f.letter f.testAt) f.afterCash f.other.amount f.paid f.letter.what.amount).1]
  exact ⟨fun x => ⟨((debitLimit f p f.letter).2.2.2 x).1,((debitLimit f p f.letter).2.2.2 x).1,x⟩,
    fun y => y.2.2⟩

theorem served (f : Events) (h : f.Admissible) (p : Plan) (ok : 0<f.actual p) :
    f.letter.what.received=some f.testAt ∧
    f.letter.what.toParty=f.sale.buyer ∧ p.noBar=true ∧
    (f.other.obligor=f.principal.lender → ∀ k, f.other.term=.on k → k.earlier f.sale.arrived=true) := by
  have a := ((posted f h p).mp ok).1
  rcases a with a|a
  · have b := f.identity p _ _ a
    exact ⟨a.2.1,b.2.2.2.1,b.2.2.2.2.2.2.2.2.2,fun _ k => f.fixedTerm p _ _ k a⟩
  · obtain ⟨_,next,_,bar,_,dest,_,_,_,_,_,arrived,_⟩ := a
    exact ⟨arrived,dest,bar,fun old => False.elim ((f.parties h).2.2.2.1 (old.symm.trans next))⟩

theorem noReceipt (f : Events) (h : f.Admissible) (p : Plan)
    (noneYet : f.letter.what.received=none) : f.actual p=0 := by
  cases k : f.actual p with
  | zero => rfl
  | succ n =>
    have j := (served f h p (by omega)).1
    rw [noneYet] at j
    cases j

theorem noDuplicate (f : Events) (p : Plan) :
    f.paid+f.actual p+(f.afterCash-f.actual p)=f.principal.amount ∧
    f.actual p+(f.other.amount-f.actual p)=f.other.amount ∧
    f.actual p≤f.letter.what.amount := by
  have a : f.afterCash+f.paid=f.principal.amount := f.residual_face.1
  have b : f.actual p≤f.afterCash ∧ f.actual p≤f.other.amount ∧ f.actual p≤f.letter.what.amount :=
    ⟨(debitLimit f p f.letter).1,(debitLimit f p f.letter).2.1,(debitLimit f p f.letter).2.2.1⟩
  omega
end Events
end Dogma.Joined
