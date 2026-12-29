import Dogma.AncillaryExpenseBoundary
import Dogma.SeparateAnswers
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

namespace Dogma.AncillaryExpense
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Repeat.Immediate.SeriesLink.Inbox
open Bases (Frame Cell)
open Bundle (Rated)



def evidenceAt (f : Frame) (q : Question) (e : Edge) (l : Pair.Letter) :=
  let d := f.instruction.duty
  let a := Series.info (form q l) e.last
  Positions.restrict (instant d.paid) (instant e.row.event) a.dispatch a.delivery
    (originalFile f.book a d e.row.event)

def compatible (e : Edge) (w : Repeat.Facts) (xs : List Cell) :=
  xs.all fun x => before x.history.e.second e.row.event &&
    (!x.facts.otherKnowledge || w.otherKnowledge)

def Follows (e : Edge) (w : Repeat.Facts) (xs : List Cell) :=
  ∀ x ∈ xs, before x.history.e.second e.row.event = true ∧
    (x.facts.otherKnowledge = true → w.otherKnowledge = true)

theorem compatible_iff (e w xs) : compatible e w xs = true ↔ Follows e w xs := by
  have imp (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
    cases a <;> cases b <;> decide
  simp only [compatible,List.all_eq_true,Bool.and_eq_true,imp,Follows]



def chains (v : Bases.Reading) (f : Frame) (s : Packet) (q : Question) (e : Edge)
    (l : Pair.Letter) : List (List Cell) :=
  match Series.trace f.book (form q l) e.core with
  | .error _ => []
  | .ok hs => Bases.choose v s q l hs

theorem chains_iff (v f s q e l xs) :
    xs ∈ chains v f s q e l ↔
      Series.Attached f.book (form q l) e.core (xs.map Cell.history) ∧
      Bases.Joint v s q l xs := by
  rw [←Series.read_iff]
  cases t : Series.trace f.book (form q l) e.core <;>
    simp [chains,t,Bases.choose_iff,eq_comm]

def checkChain (i : Integrated.Request) (f : Frame) (q : Question) (e : Edge)
    (w : Repeat.Facts) (xs : List Cell) :=
  compatible e w xs && decide (Series.limits (xs.map Bases.previousRow) = e.contract.limit) &&
    decide (Bases.Separate.missing i f q xs = [])

structure Version where
  mail : List Rated
  side : Repeat.Facts
  finding : Bases.Finding
  deriving Repr, DecidableEq

def scenario (v : Bases.Reading) (i : Integrated.Request) (f : Frame) (s : Packet)
    (q : Question) (e : Edge) (ys : List Rated) (w : Repeat.Facts) :=
  let l := digest s.asOf ys
  ((chains v f s q e l).filter (checkChain i f q e w)).map
    fun xs => Version.mk ys w (Bases.outcome s q l xs)

def enumerate (v : Bases.Reading) (i : Integrated.Request) (f : Frame) (s : Packet)
    (q : Question) (e : Edge) :=
  if full s = true ∧ f.book.planIssues = [] then
    (Inbox.options s).bind fun ys =>
      (Repeat.worlds (evidenceAt f q e (digest s.asOf ys))).bind (scenario v i f s q e ys)
  else []


def Core (v : Bases.Reading) (i : Integrated.Request) (f : Frame) (s : Packet)
    (q : Question) (e : Edge) (ys : List Rated) (u : Bases.Finding) :=
  let l := digest s.asOf ys
  Series.Attached f.book (form q l) e.core (u.course.map Cell.history) ∧
  Bases.Joint v s q l u.course ∧
  Series.limits (u.course.map Bases.previousRow) = e.contract.limit ∧
  Bases.Separate.Explained i f q u.course ∧ u.common = Bases.ways s q l u.course

theorem enumerate_iff (v i f s q e ys w u) :
    Version.mk ys w u ∈ enumerate v i f s q e ↔
    full s = true ∧ f.book.planIssues = [] ∧ Admissible s ys ∧
    Extends (evidenceAt f q e (digest s.asOf ys)) w ∧ Follows e w u.course ∧
    Core v i f s q e ys u := by
  unfold enumerate
  split
  · rename_i h
    simp only [Dogma.Joint.collect,scenario,List.mem_map,List.mem_filter,checkChain,
      Bool.and_eq_true,decide_eq_true_eq,Bases.Separate.complete_iff,compatible_iff,
      chains_iff,Inbox.options_iff,Repeat.worlds_iff,Version.mk.injEq]
    constructor
    · rintro ⟨_,a,_,b,xs,⟨⟨t,j⟩,⟨r,k⟩,c⟩,rfl,rfl,rfl⟩
      exact ⟨h.1,h.2,a,b,r,t,j,k,c,rfl⟩
    · rintro ⟨_,_,a,b,r,t,j,k,c,p⟩
      exact ⟨ys,a,w,b,u.course,⟨⟨t,j⟩,⟨r,k⟩,c⟩,rfl,rfl,by
        cases u
        simp only [Bases.outcome,Bases.Finding.mk.injEq,true_and]
        exact p.symm⟩
  · rename_i h
    simp only [List.not_mem_nil,false_iff]
    exact fun p => h ⟨p.1,p.2.1⟩

abbrev Legacy := (Except Integrated.Error Integrated.Report ×
  Option (Frame × Bases.SecondLook.Verdict)) × Option Bases.Separate.Record

structure Report where
  reading : Bases.Reading
  request : Integrated.Request
  packet : Packet
  question : Question
  previous : Legacy
  supplement : Option (Frame × Except Stop (Edge × List Version))

def review (v : Bases.Reading) (i : Integrated.Request) (s : Packet) (q : Question) : Report :=
  let old := Bases.Separate.study v i s q
  ⟨v,i,s,q,old,(Bases.frame v i s q).map fun f =>
    (f,(locate i f q).map fun e => (e,enumerate v i f s q e))⟩

def Report.sources (r : Report) := r.supplement.map fun a => audit a.1

def Report.results (r : Report) : List Version :=
  match r.supplement with
  | some (_,.ok (_,xs)) => xs
  | _ => []

def display (r : Report) :=
  r.supplement.map fun t =>
    (t.1.stamp,t.1.instruction,audit t.1,t.2.map fun y =>
      (y.1,y.2.map fun a => (a.side,Bases.Separate.showLine r.request t.1 r.packet
        r.question a.mail a.finding)))

theorem preserves (v i s q) :
    let r := review v i s q
    r.reading = v ∧ r.request = i ∧ r.packet = s ∧ r.question = q ∧
    r.previous = Bases.Separate.study v i s q ∧
    r.previous.1.1 = Integrated.evaluate i strict ∧
    r.request.input.story.raw.events = i.input.story.raw.events ∧
    r.request.documents = i.documents ∧ r.request.payouts = i.payouts ∧
    r.request.base.offers = i.base.offers := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def Published (v i s q f e ys w u) :=
  ∃ xs, (review v i s q).supplement = some (f,.ok (e,xs)) ∧ Version.mk ys w u ∈ xs

theorem criterion (v i s q f e ys w u) :
    Published v i s q f e ys w u ↔
    Bases.Ready v i s q f ∧ Located i f q e ∧ full s = true ∧
    Bases.SecondLook.Coherent i f.book ∧ Admissible s ys ∧
    Extends (evidenceAt f q e (digest s.asOf ys)) w ∧ Follows e w u.course ∧
    Core v i f s q e ys u := by
  constructor
  · rintro ⟨xs,g,m⟩
    obtain ⟨a,t,h⟩ := Option.map_eq_some'.mp g
    obtain ⟨rfl,k⟩ := Prod.mk.inj h
    have ready := (Bases.frame_iff ..).mp t
    cases b : locate i a q with
    | error => simp [b,Except.map] at k
    | ok c =>
      simp only [b,Except.map,Except.ok.injEq,Prod.mk.injEq] at k
      obtain ⟨rfl,rfl⟩ := k
      obtain ⟨p,j,l,y⟩ := (enumerate_iff ..).mp m
      exact ⟨ready,(locate_iff ..).mp b,p,
        (Bases.SecondLook.plan (Bases.SecondLook.primary ready)).mp j,l,y⟩
  · rintro ⟨a,b,p,j,l,y⟩
    refine ⟨enumerate v i f s q e,?_,(enumerate_iff ..).mpr ⟨p,
      (Bases.SecondLook.plan (Bases.SecondLook.primary a)).mpr j,l,y⟩⟩
    simp [review,(Bases.frame_iff ..).mpr a,(locate_iff ..).mpr b,Except.map]

theorem results_iff (v i s q ys w u) :
    Version.mk ys w u ∈ (review v i s q).results ↔ ∃ f e, Published v i s q f e ys w u := by
  unfold Report.results Published
  cases g : (review v i s q).supplement with
  | none => simp
  | some pair =>
    obtain ⟨f,a⟩ := pair
    cases a with
    | error => simp
    | ok t => cases t; simp [and_assoc,eq_comm]



inductive ScopeAt where
  | unlisted
  | blocked (reason : Stop)
  | noVersion
  | outside
  | core
  deriving Repr, DecidableEq

def Report.probe (r : Report) (j : EventId) : Option (FilingReview.Basis × ScopeAt) :=
  r.supplement.map fun a =>
    let state : ScopeAt :=
      if j ∉ inventory a.1 then .unlisted else
      match a.2 with
      | .error err => .blocked err
      | .ok (_,[]) => .noVersion
      | .ok (e,_::_) => if j = e.last.source then .outside else .core
    (FilingReview.basis a.1.book.answer.principal j,state)

theorem blocked_iff (v i s q j b stop) :
    (review v i s q).probe j = some (b,.blocked stop) ↔
    ∃ f, Bases.Ready v i s q f ∧ j ∈ inventory f ∧
      FilingReview.basis f.book.answer.principal j = b ∧ locate i f q = .error stop := by
  simp only [Report.probe,review,Option.map_map,Option.map_eq_some',
    Function.comp_apply,Prod.mk.injEq,Bases.frame_iff]
  apply exists_congr
  intro f
  apply and_congr_right
  intro _
  by_cases m : j ∈ inventory f
  · cases locate i f q with
    | error er => simp [m,Except.map]
    | ok e =>
      simp only [if_neg (not_not_intro m),Except.map]
      cases h : enumerate v i f s q e <;> by_cases z : j = e.last.source <;>
        simp [z,m,h]
  · simp [m]

end Dogma.AncillaryExpense
