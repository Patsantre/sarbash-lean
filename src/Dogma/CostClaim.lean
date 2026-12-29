import Dogma.CessionFeeTests
set_option autoImplicit false
namespace Dogma.Cession.Cost

theorem parties (v method f t xs z claimant p unit n)
    (h : review v method f t xs=some z) :
    demand z claimant p unit n=true ↔ claimant=f.event.move.debtor ∧
      (p=f.event.move.old ∨ p=f.event.move.next) ∧ unit=f.unit ∧
      0<n ∧ n≤z.openSum := by
  obtain ⟨_,_,_,m,u,_⟩ := (review_iff ..).mp h
  rw [demand_iff,m,u]

theorem partialPay (v method f t xs z claimant p unit n)
    (h : review v method f t xs=some z)
    (d : demand z claimant p unit n=true) :
    let a := totals v f t xs
    a.old+a.buyer+n≤principal method a := by
  obtain ⟨_,_,_,_,_,k⟩ := (review_iff ..).mp h
  obtain ⟨_,_,_,pos,size⟩ := (demand_iff ..).mp d
  simp only [Calculated] at k
  dsimp
  omega

theorem forecastParties (v method f t xs g z w)
    (h : actualAndGoal v method f t xs g=some (z,w)) :
    z.move=f.event.move ∧ w.move=f.event.move ∧ z.unit=f.unit ∧ w.unit=f.unit := by
  simp only [actualAndGoal,Option.map_eq_some'] at h
  obtain ⟨a,x,g⟩ := h
  obtain ⟨_,_,_,p,q,_⟩ := (review_iff ..).mp x
  cases g
  exact ⟨p,rfl,q,rfl⟩

namespace Trials
open Cession.Trials
def mayAsk (xs : List (Item Entry)) (against n : Nat) (who:=2) (currency:=1) :=
  (query .paragraph sample xs).any fun z => demand z who against currency n
def half := spending ++ [advance 6 8 3 1]
def allPaid := half ++ [advance 7 9 6 1]
def changed := {m with next:=8}
def other := {sample with event:={sample.event with move:=changed,cause:=.agreement ⟨3,8,true,true,40⟩}}
def newFee := Item.mk 5 17 (Moment.mk 7 1) (Entry.fee changed 2 1 2 0 true true)

theorem twoCreditors :
    mayAsk spending 3 2=true ∧ mayAsk spending 6 2=true ∧ mayAsk spending 8 2=false ∧
    mayAsk spending 6 2 3=false ∧ mayAsk spending 6 2 2 4=false ∧
    mayAsk half 6 2=false ∧ mayAsk half 6 1=true ∧ mayAsk half 3 1=true ∧
    mayAsk allPaid 3 1=false ∧ mayAsk allPaid 6 1=false ∧
    query .paragraph other spending=some ⟨0,0,0,0,changed,1⟩ ∧
    query .paragraph other [newFee,advance 6 8 3 1]=some ⟨2,0,2,0,changed,1⟩ ∧
    query .paragraph sample [newFee]=some ⟨0,0,0,0,m,1⟩ := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Cession.Cost
