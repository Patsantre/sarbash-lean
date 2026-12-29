import Dogma.LinkedAllowed
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 12500000
namespace Dogma.RefundDoubt.Other.Linked
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Bundle (Rated)
open IndependentFacts (priorCases Possible priorCases_iff populated)

def atLetters (mode : Mode) (v : Bases.Reading) (i : Request) (s : Packet) (q : Question)
    (f : Frame) (ys : List Rated) :=
  agree (priorCases v s q f ys) fun xs =>
    if allowed mode v i s q f ys xs then some (table s q ⟨f,ys,xs⟩) else none

def check (mode : Mode) (v : Bases.Reading) (i : Request) (s : Packet) (q : Question) := do
  let f ← frame .separate i s q
  if full s && f.book.planIssues.isEmpty then
    agree (options s) (atLetters mode v i s q f)
  else none

def Agreed (mode : Mode) (v : Bases.Reading) (i : Request) (s : Packet) (q : Question)
    (z : List Position) :=
  ∃ f, Ready .separate i s q f ∧ full s=true ∧ SecondLook.Coherent i f.book ∧
    (∃ ys, Admissible s ys) ∧ ∀ ys, Admissible s ys →
    (∃ xs, Possible v s q f ys xs) ∧
    ∀ xs, Possible v s q f ys xs →
      Allowed mode v i s q f ys xs ∧ table s q ⟨f,ys,xs⟩=z

theorem atLetters_iff (mode v i s q f ys z) :
    atLetters mode v i s q f ys=some z ↔
    (∃ xs, Possible v s q f ys xs) ∧
    ∀ xs, Possible v s q f ys xs →
      Allowed mode v i s q f ys xs ∧ table s q ⟨f,ys,xs⟩=z := by
  simp only [atLetters,agree_iff,priorCases_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro xs
  cases h : allowed mode v i s q f ys xs <;> simp [← allowed_iff,h]

theorem check_iff (mode v i s q z) :
    check mode v i s q=some z ↔ Agreed mode v i s q z := by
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

theorem every {mode v i s q z} (h : check mode v i s q = some z)
    {f ys xs} (a : Ready .separate i s q f) (m : Admissible s ys)
    (p : Possible v s q f ys xs) :
    Proven mode v i s q ⟨f,ys,xs⟩ ∧ table s q ⟨f,ys,xs⟩ = z := by
  obtain ⟨d,b,u,k,_,w⟩ := (check_iff ..).mp h
  obtain rfl := IndependentFacts.sameFrame b a
  obtain ⟨⟨r,g,c⟩,e⟩ := (w ys m).2 xs p
  exact ⟨⟨a,u,m,k,r,g,c⟩,e⟩

theorem each {mode v i s q z} (h : check mode v i s q = some z)
    {f ys xs} (a : Ready .separate i s q f) (m : Admissible s ys)
    (p : Possible v s q f ys xs) (y : Position) :
    y ∈ z ↔ ∃ x ∈ xs, Matches v s q ⟨f,ys,xs⟩ x y := by
  obtain ⟨r,e⟩ := every h a m p
  rw [←e,table,List.mem_map]
  exact ⟨fun ⟨x,j,k⟩ => ⟨x,j,(position_iff r j _).mp k⟩,
    fun ⟨x,j,k⟩ => ⟨x,j,(position_iff r j _).mpr k⟩⟩


theorem extendsOldAnswer {v i s q z} (old : Other.check v i s q = some z) (mode) :
    check mode v i s q = some z := by
  obtain ⟨f,a,b,c,d,g⟩ := (Other.check_iff ..).mp old
  refine (check_iff ..).mpr ⟨f,a,b,c,d,fun ys m => ⟨(g ys m).1,?_⟩⟩
  intro xs x
  obtain ⟨u,j⟩ := (g ys m).2 xs x
  exact ⟨extendsOld u mode,j⟩


def fromList (mode : Mode) (v : Bases.Reading) (i : Request) (s : Packet) (q : Question) :=
  if NoticeLog.admits i s q then check mode v (NoticeLog.complete i s q) s q else none

theorem list_iff (mode v i s q z) :
    fromList mode v i s q = some z ↔
    NoticeLog.Record i s q ∧ Agreed mode v (NoticeLog.complete i s q) s q z := by
  cases e : NoticeLog.admits i s q <;> simp [fromList,← NoticeLog.admits_iff,e,check_iff]

theorem existsCase {mode v i s q z} (h : fromList mode v i s q = some z) :
    ∃ c, Proven mode v (NoticeLog.complete i s q) s q c ∧ table s q c = z := by
  obtain ⟨_,f,a,u,k,⟨ys,m⟩,w⟩ := (list_iff ..).mp h
  obtain ⟨⟨xs,e⟩,b⟩ := w ys m
  have j := b xs e
  exact ⟨⟨f,ys,xs⟩,⟨a,u,m,k,j.1⟩,j.2⟩

theorem listEach {mode v i s q z} (h : fromList mode v i s q = some z)
    {f ys xs} (a : Ready .separate (NoticeLog.complete i s q) s q f)
    (m : Admissible s ys) (p : Possible v s q f ys xs) (y : Position) :
    y ∈ z ↔ ∃ x ∈ xs, Matches v s q ⟨f,ys,xs⟩ x y :=
  each ((check_iff ..).mpr ((list_iff ..).mp h).2) a m p y



structure Report where
  original : Request
  first : Except Integrated.Error Integrated.Report
  reviewed : Option (Except Integrated.Error Integrated.Report)
  mode : Mode
  reading : Bases.Reading
  mail : Packet
  query : Question
  sheet : Option Frame
  positions : Option (List Position)

def report (mode : Mode) (v : Bases.Reading) (i : Request) (s : Packet) (q : Question) : Report :=
  let k := NoticeLog.complete i s q
  let ok := NoticeLog.admits i s q
  ⟨i,Integrated.evaluate i strict,
    if ok then some (Integrated.evaluate k strict) else none,
    mode,v,s,q,if ok then frame .separate k s q else none,fromList mode v i s q⟩

theorem unchanged (mode v i s q) :
    let r := report mode v i s q
    let k := NoticeLog.complete i s q
    r.original=i ∧ r.first=Integrated.evaluate i strict ∧
    r.positions=fromList mode v i s q ∧ k.base.story=i.base.story ∧
    k.base.facts=i.base.facts ∧ k.base.offers=i.base.offers ∧ k.documents=i.documents ∧
    k.payouts=i.payouts ∧
    (NoticeLog.Record i s q → r.reviewed=some (Integrated.evaluate k strict) ∧
      r.sheet=frame .separate k s q) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro a
  simp [report,NoticeLog.admits_iff,a]

end Dogma.RefundDoubt.Other.Linked
