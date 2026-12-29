import Dogma.MortalEstate
set_option autoImplicit false
namespace Dogma.Mortal

theorem unity (f a c s d l m b) :
    enforce f a c s d l m=some (b,.gone,0) ↔
    acquire f a c s d=some b ∧ b.debtor=b.creditor ∧ l=false ∧ m=false := by
  cases v : acquire f a c s d with
  | none => simp [enforce,v]
  | some z =>
    by_cases h : z=b
    · subst z
      cases e : Unity.rule b l m <;> simp [enforce,v,e,←Unity.normal]
    · simp [enforce,v,h]

theorem identity (f a c s d l m b) :
    enforce f a c s d l m=some (b,.gone,0) ↔
      acquire f a c s d=some b ∧
      a.heir=party f.debt (if f.role=.debtor then .creditor else .debtor) ∧ l=false ∧ m=false := by
  rw [unity]
  apply and_congr_right
  intro h
  obtain ⟨n,_,_,_,rfl⟩ := (entitled ..).mp h
  cases e : f.role <;> simp [passed,e,Cession.replace,party,eq_comm]




def after (f : Case) (a : Assent) (b : Bond) (t : Moment) (xs : List (Item Delivery)) :=
  Trace.ordered (f.receipts++xs) &&
    xs.all fun p => b.direct p && a.date.through p.time && p.time.through t

def balanceOf (f : Case) (a : Assent) (c s : Moment) (d l m : Bool)
    (xs : List (Item Delivery)) := do
  let (b,r,k) ← enforce f a c s d l m
  if r==Unity.Fate.separate && after f a b c xs then
    let p := volume b c xs
    some (b.units-p,k-p,p-k)
  else none

theorem amount (f a c s d l m xs z) :
    balanceOf f a c s d l m xs=some z ↔
      ∃ b k, enforce f a c s d l m=some (b,.separate,k) ∧
      Trace.Admissible (f.receipts++xs) ∧
      (∀ e ∈ xs, Qualifies b e ∧ a.date.through e.time=true ∧ e.time.through c=true) ∧
      ∃ p, Received b c xs p ∧ (b.units-p,k-p,p-k)=z := by
  cases h : enforce f a c s d l m with
  | none => simp [balanceOf,h]
  | some u =>
    obtain ⟨b,r,k⟩ := u
    cases r <;> simp [balanceOf,h,after,Trace.ordered_iff,List.all_eq_true,direct_iff,
                      ←received_iff,and_assoc]

def surety (f : Case) (a : Assent) (c s : Moment) (d l m : Bool)
    (ceiling paidBySurety reimbursed : Nat) := do
  let (b,r,_) ← enforce f a c s d l m
  if f.role==Cession.Side.debtor && r==Unity.Fate.separate &&
      permits f.shape .creditor .singular then
    Personal.Rank.dossier (fund f a) c b.units ceiling paidBySurety reimbursed else none

theorem equalTerms (f a c s d l m b k cap p r)
    (h : enforce f a c s d l m=some (b,.separate,k)) (v : f.role=.debtor)
    (transferable : permits f.shape .creditor .singular=true) :
    surety f a c s d l m cap p r=Personal.Rank.dossier (fund f a) c b.units cap p r := by
  simp [surety,h,v,transferable]
end Dogma.Mortal
