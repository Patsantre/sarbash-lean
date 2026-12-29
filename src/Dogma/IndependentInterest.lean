import Dogma.OneBreach


set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Overdue.OneBreach
open Redress.Fault.Trials (day)
open Overlap (Clause)
inductive Status where
  | absent | separate | unproved | established
  deriving DecidableEq, Repr

def consider (n : Nat) : Option Harm → Status × Option Harm
  | none => (.absent,none)
  | some h =>
      if belongs h ⟨n,9⟩ (day 7) then
        if h.cause then (.established,some h) else (.unproved,none)
      else (.separate,none)

inductive Conclusion where
  | badTape | earlyLossPayment | noCalculation | available
  deriving DecidableEq, Repr

structure Review where
  damage : Status
  options : List (Overlap.Rule × Overlap.Dated.Account)
  calculation : Conclusion

def explain (n : Nat) (loss : Moment) (ps : Overlap.Dated.Tape)
    (zs : List (Overlap.Rule × Overlap.Dated.Account)) :=
  if !Trace.ordered ps then Conclusion.badTape
  else if !Overlap.Dated.timed incident keys ⟨n,9⟩ (day 7) loss ps then .earlyLossPayment
  else if zs.isEmpty then .noCalculation else .available



def review (n : Nat) (ask : Bool) (x : Option Clause) (h : Option Harm)
    (ps : Overlap.Dated.Tape) (u := Overlap.PaymentUse.common) :=
  let q := consider n h
  let d := losses q.2
  let zs := account n ask x d ps u
  Review.mk q.1 zs (explain n d.1 ps zs)

theorem whenever (n ask x h ps u) :
    (review n ask x (some h) ps u).1=.established ↔ sustained h ⟨n,9⟩ (day 7)=true := by
  rw [proofOfHarm]
  cases e : belongs h ⟨n,9⟩ (day 7) <;> cases p : h.cause <;> simp [review,consider,e,p]

theorem independent (n ask x h ps u) (no : sustained h ⟨n,9⟩ (day 7)≠true) :
    (review n ask x (some h) ps u).2=(review n ask x none ps u).2 := by
  rw [Ne,proofOfHarm] at no
  cases e : belongs h ⟨n,9⟩ (day 7) <;> cases p : h.cause <;>
    simp [review,consider,e,p] at no ⊢

theorem alsoInDocket (n ask x h ps u) (fit : belongs h ⟨n,9⟩ (day 7)=true) :
    docket n ask x h ps u=(review n ask x (some h) ps u).2 := by
  cases p : h.cause <;> simp [review,consider,docket,losses,fit,p]

theorem withoutTransfers (d : Overlap.Triple) (u : Overlap.PaymentUse) :
    (Overlap.Dated.post u d ⟨0,0,0⟩ ⟨0,0,0⟩).remaining=d := by
  cases d
  cases u <;> simp [Overlap.Dated.post,Overlap.Dated.applyEarly,Overlap.applyCash,
    Overlap.recognized,Overlap.balance,Overlap.Triple.total] <;> omega

theorem excess (t k c s loss i p l use z)
    (h : Overlap.Dated.settle t k c s loss [] .interest i p l use=some z) :
    z.remaining=⟨i,0,l-i⟩ ∧ z.remaining.total=max i l := by
  obtain ⟨_,_,_,_,_,d,b,rfl⟩ := (Overlap.Dated.settle_iff ..).mp h
  have eq : d=⟨i,0,l-i⟩ := (Option.some.inj b).symm
  subst d
  change (Overlap.Dated.post use _ ⟨0,0,0⟩ ⟨0,0,0⟩).remaining=_ ∧
    (Overlap.Dated.post use _ ⟨0,0,0⟩ ⟨0,0,0⟩).remaining.total=_
  rw [withoutTransfers]
  simp only [Overlap.Triple.total,true_and]
  omega

def keep := some {article with effect:=Overlap.Exception.keepInterest}
def test (h : Option Harm) (ps : Overlap.Dated.Tape := []) :=
  let r := review 4 true keep h ps
  (r.1,r.2.map fun a => a.2.remaining)
def toLoss := {pay 7 with what:={(pay 7).what with transfer:=⟨11,10,20,.money 1,7⟩}}
theorem alternatives :
    test none=(.absent,[⟨2,0,0⟩]) ∧
    test (some {hurt with known:=day 8})=(.separate,[⟨2,0,0⟩]) ∧
    test (some {hurt with source:={incident with id:=20}})=(.separate,[⟨2,0,0⟩]) ∧
    test (some {hurt with cause:=false})=(.unproved,[⟨2,0,0⟩]) ∧
    test (some {hurt with cause:=false}) [toLoss]=(.unproved,[⟨2,0,0⟩]) ∧
    linked 4 true keep {hurt with cause:=false} []=[⟨2,0,0⟩] ∧
    test (some (harm 0))=(.established,[⟨2,0,0⟩]) ∧
    test (some (harm 2))=(.established,[⟨2,0,0⟩]) ∧
    test (some (harm 3))=(.established,[⟨2,0,1⟩]) ∧
    test (some hurt)=(.established,[⟨2,0,17⟩]) ∧
    test (some hurt) [toLoss]=(.established,[⟨2,0,10⟩]) := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.OneBreach
