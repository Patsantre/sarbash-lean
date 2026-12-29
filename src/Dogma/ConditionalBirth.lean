import Dogma.WillCases



set_option autoImplicit false
namespace Dogma.Conditions.Birth
open Influence Trials

structure Promise where
  fee : Bond
  contest : Key
  signed : Moment
  agreed : Bool
  permitted : Bool
  deriving Repr, DecidableEq

def binding (p : Promise) (t : Moment) :=
  monetary p.fee && p.agreed && p.permitted && p.signed.through t

def clause (p : Promise) : Term :=
  ⟨p.fee.deal,p.signed,.win p.fee.debtor p.contest,.create,p.permitted,p.agreed⟩

def claimAt (v : Source) (p : Promise) (xs : List (Item Incident)) (t : Moment) :=
  if binding p t && supports v (clause p) xs t then some p.fee else none

def ask (v : Source) (p : Promise) (xs : List (Item Incident)) (t : Moment) (q : Demand) :=
  (claimAt v p xs t).any (fun b => b.matches q)

theorem ask_iff (v p xs t q) :
    ask v p xs t q = true ↔
    v = .commentary ∧ binding p t = true ∧ Trace.Admissible (through xs t) ∧
    (∃ e ∈ xs, e.deal = p.fee.deal ∧ e.what = .win p.fee.debtor p.contest ∧
       p.signed.through e.time = true ∧ e.time.through t = true) ∧
    Owes p.fee q.against q.byWhom q.conduct q.object q.quantity := by
  have test : ask v p xs t q = true ↔ binding p t = true ∧ supports v (clause p) xs t = true ∧
      p.fee.matches q = true := by
    unfold ask claimAt
    cases binding p t <;> cases supports v (clause p) xs t <;> simp [Option.any]
  rw [test,positive,demand_iff]
  simp only [clause,catalogue,binding,Bool.and_eq_true]
  simp [and_assoc,and_left_comm,and_comm]

def success : Promise :=
  ⟨⟨85,7,2,.agreement,10,30,.doAct,.money 1,20⟩,77,⟨1,0⟩,true,true⟩

def gained (rival : Nat) (submits : Bool) :=
  ask .commentary success (outcome 10 rival submits) ⟨4,0⟩ success.fee.answer

theorem arises (rival submits) :
    gained rival submits = true ↔ submits = true ∧ rival < 5 := by
  simp only [gained,outcome,Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i h
    exact ⟨fun _ => h,fun _ => rfl⟩
  · rename_i h
    exact ⟨by intro v; contradiction,fun i => False.elim (h i)⟩

theorem independent (a : Nat) :
    ∃ b ∈ [4,6], ∀ w, gained a w = gained b w := by
  by_cases h : a < 5
  · exact ⟨4,by simp,by intro w; simp [gained,outcome,h]⟩
  · exact ⟨6,by simp,by intro w; simp [gained,outcome,h]⟩

theorem canCreate :
    classify success.fee 10 .yes [4,6] gained = some (.mixed 10) ∧
    binding success ⟨3,0⟩ = true ∧
    claimAt .commentary success [victory 4] ⟨3,0⟩ = none ∧
    claimAt .commentary success [victory 4] ⟨4,0⟩ = some success.fee ∧
    gained 4 false = false ∧ gained 4 true = true ∧ gained 6 true = false := by decide

theorem limits :
    let fee := success.fee
    let win := [victory 4]
    claimAt .quotation success win cut = none ∧
    claimAt .commentary {success with agreed:=false} win cut = none ∧
    claimAt .commentary {success with contest:=78} win cut = none ∧
    claimAt .commentary success [victory 4 20] cut = none ∧
    claimAt .commentary success [victory 0] cut = none ∧
    ask .commentary success win cut {fee.answer with quantity:=21} = false ∧
    ask .commentary success win cut {fee.answer with byWhom:=20} = false ∧
    competition {leaseFile true false 5 with notices:=[]} 77 win ⟨7,0⟩ = false := by decide

end Dogma.Conditions.Birth
