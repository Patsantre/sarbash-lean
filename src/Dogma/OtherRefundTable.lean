import Dogma.OtherRefundProof

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Dogma.RefundDoubt.Other
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Bundle (Rated)
open IndependentFacts (priorCases Possible priorCases_iff populated)



def agree {α β : Type} [DecidableEq β] (xs : List α) (g : α → Option β) : Option β :=
  match xs with
  | [] => none
  | x::ys => do
    let b ← g x
    if ys.all (fun y => decide (g y=some b)) then some b else none

theorem agree_iff {α β : Type} [DecidableEq β] (xs : List α) (g : α → Option β) (b : β) :
    agree xs g = some b ↔ (∃ x, x ∈ xs) ∧ (∀ x ∈ xs, g x = some b) := by
  cases xs with
  | nil => simp [agree]
  | cons x ys =>
    have live : ∃ y, y ∈ x::ys := ⟨x,.head _⟩
    rw [and_iff_right live]
    cases h : g x with
    | none => simp [agree,h]
    | some a =>
      by_cases e : a=b
      · subst b
        simp [agree,h,List.all_eq_true]
      simp [agree,h,e,List.all_eq_true]

def table (s : Packet) (q : Question) (c : Case) :=
  c.costs.map (position s q c)

def atLetters (v : Bases.Reading) (i : Request) (s : Packet) (q : Question)
    (f : Frame) (ys : List Rated) :=
  agree (priorCases v s q f ys) fun xs =>
    if allowed v i s q f ys xs then some (table s q ⟨f,ys,xs⟩) else none

def check (v : Bases.Reading) (i : Request) (s : Packet) (q : Question) := do
  let f ← frame .separate i s q
  if full s && f.book.planIssues.isEmpty then
    agree (options s) (atLetters v i s q f)
  else none

def Agreed (v : Bases.Reading) (i : Request) (s : Packet) (q : Question)
    (z : List Position) :=
  ∃ f, Ready .separate i s q f ∧ full s=true ∧ SecondLook.Coherent i f.book ∧
    (∃ ys, Admissible s ys) ∧ ∀ ys, Admissible s ys →
    (∃ xs, Possible v s q f ys xs) ∧
    ∀ xs, Possible v s q f ys xs →
      Allowed v i s q f ys xs ∧ table s q ⟨f,ys,xs⟩=z

theorem atLetters_iff (v i s q f ys z) :
    atLetters v i s q f ys=some z ↔
    (∃ xs, Possible v s q f ys xs) ∧
    ∀ xs, Possible v s q f ys xs →
      Allowed v i s q f ys xs ∧ table s q ⟨f,ys,xs⟩=z := by
  simp only [atLetters,agree_iff,priorCases_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro xs
  cases h : allowed v i s q f ys xs <;> simp [← allowed_iff,h]

theorem check_iff (v i s q z) :
    check v i s q=some z ↔ Agreed v i s q z := by
  have nil (a : List PlanCheck.Issue) : a.isEmpty = true ↔ a=[] := by
    cases a <;> simp [List.isEmpty]
  simp only [check,bind,Option.bind_eq_some,Agreed,←frame_iff]
  apply exists_congr
  intro f
  apply and_congr_right
  intro h
  have p := SecondLook.plan (SecondLook.primary ((frame_iff ..).mp h))
  split
  · next a =>
    simp only [Bool.and_eq_true,nil,p] at a
    simp only [a,agree_iff,options_iff,atLetters_iff,true_and]
  · next a =>
    simp only [Bool.and_eq_true,nil,p] at a
    exact ⟨by simp,fun e => (a ⟨e.1,e.2.1⟩).elim⟩

theorem every {v i s q z} (h : check v i s q = some z)
    {f ys xs} (a : Ready .separate i s q f) (m : Admissible s ys)
    (p : Possible v s q f ys xs) :
    Proven v i s q ⟨f,ys,xs⟩ ∧ table s q ⟨f,ys,xs⟩ = z := by
  obtain ⟨d,b,u,k,_,w⟩ := (check_iff ..).mp h
  obtain rfl := IndependentFacts.sameFrame b a
  obtain ⟨⟨r,g,c⟩,e⟩ := (w ys m).2 xs p
  exact ⟨⟨a,u,m,r,k,g,c⟩,e⟩

theorem each {v i s q z} (h : check v i s q = some z)
    {f ys xs} (a : Ready .separate i s q f) (m : Admissible s ys)
    (p : Possible v s q f ys xs) (y : Position) :
    y ∈ z ↔ ∃ x ∈ xs, Matches v s q ⟨f,ys,xs⟩ x y := by
  obtain ⟨r,e⟩ := every h a m p
  rw [←e,table,List.mem_map]
  exact ⟨fun ⟨x,j,k⟩ => ⟨x,j,(position_iff r j _).mp k⟩,
    fun ⟨x,j,k⟩ => ⟨x,j,(position_iff r j _).mpr k⟩⟩

def report (v : Bases.Reading) (i : Request) (s : Packet) (q : Question) :=
  (i,Integrated.evaluate i strict,frame .separate i s q,check v i s q)

theorem unchanged (v i s q) :
    (report v i s q).1=i ∧ (report v i s q).2.1=Integrated.evaluate i strict ∧
    (report v i s q).2.2.1=frame .separate i s q ∧
    (report v i s q).2.2.2=check v i s q := ⟨rfl,rfl,rfl,rfl⟩

end Dogma.RefundDoubt.Other
