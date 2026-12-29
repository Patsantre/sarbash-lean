import Dogma.OrderWorkTests
import Dogma.OmissionReceipt


set_option autoImplicit false
namespace Dogma.Redress.Actors.Work.Missed
open Defects (arrived)
structure Plea where
  file : Dossier
  loss : Loss
  party : Person
  deriving DecidableEq, Repr

def onTime (x : Job) := arrived {fact x false with asOf:=x.due}
def initial (x : Job) (s : Bool) := {fact x s with delivered:=false}

def valid (x : Job) :=
  x.frame.principal.debtor != x.frame.principal.creditor &&
  if x.delivered && x.frame.proposal.time.through x.asOf then x.frame.intact else true

def basis : Evidence → Option Bool
  | .yes => some true
  | .no => some false
  | _ => none

def review (x : Job) (complete : Bool) (e : Defects.Link) (a : Plea) :=
  if complete && valid x && !onTime x && (Defects.atDeadline (fact x false)).remote
  then (basis x.law).bind fun s =>
    costOf (initial x s) (.omission e) a.file a.loss a.party
  else none

theorem review_iff (x full e a b) :
    review x full e a=some b ↔ full=true ∧ valid x=true ∧ onTime x=false ∧
    Actor.Outsider (Defects.atDeadline (fact x false)) ∧
    ∃ s, Evidence.ofOption (some s)=x.law ∧
      costOf (initial x s) (.omission e) a.file a.loss a.party=some b := by
  rw [review,Defects.if_result]
  simp only [Bool.and_eq_true,Bool.not_eq_true',Actor.remote_iff,and_assoc]
  have enumerate (p : Bool → Prop) : (∃ b, p b) ↔ p false ∨ p true := by
    constructor
    · rintro ⟨b,w⟩; cases b
      · exact .inl w
      · exact .inr w
    · rintro (u|v)
      · exact ⟨false,u⟩
      · exact ⟨true,v⟩
  cases x.law <;> simp [basis,Evidence.ofOption,enumerate]

theorem trace (x full e a b) (h : review x full e a=some b) :
    e.debt=x.frame.principal.key ∧ e.performer=x.frame.proposal.what.giver ∧
    e.occasion=x.due ∧ e.caused=.yes ∧
    (∃ d ∈ x.frame.directions, d.uid=e.order ∧
      Actor.Instruction x.frame.principal (Defects.atDeadline (fact x false)).proposal d ∧
      d.time.earlier x.due=true) ∧
    a.file.act=.failure e.order e.performer ∧ b.debtor=a.party ∧
    b.creditor=x.frame.principal.creditor ∧ b.units=a.loss.units ∧
    a.file.file.breach.event=x.due := by
  obtain ⟨_,_,_,_,s,_,ok⟩ := (review_iff ..).mp h
  obtain ⟨⟨j,_⟩,r,_⟩ := (supported ..).mp ok
  obtain ⟨m,n,k,_,⟨d,z,y,i⟩,c,l⟩ := (Defects.reason ..).mp r
  have w := ((Defects.absence_iff ..).mp l).2.1.2.1 d
    (List.mem_filter.mpr ⟨z,i.2.2.2.2.2.1⟩) i
  obtain ⟨p,q,u,_,_,t,_⟩ := belongs _ _ _ _ _ _ ok
  exact ⟨m,n,k,c,⟨d,z,y,i,w⟩,j,p,q,u,t⟩

theorem address (x full e a b) (h : review x full e a=some b) :
    (x.law=.no ∧ a.party=x.frame.principal.debtor) ∨
    (x.law=.yes ∧ a.party=x.frame.proposal.what.giver) := by
  obtain ⟨_,_,_,o,s,u,ok⟩ := (review_iff ..).mp h
  have z := ((supported ..).mp ok).2.1
  have g := ((Defects.reason ..).mp z).2.2.2.2.2.2
  have w := ((Defects.absence_iff ..).mp g).2.2.2.2.2.2
  have v : (Defects.atDeadline (initial x s)).remote=true := (Actor.remote_iff ..).mpr o
  cases s
  · exact .inl ⟨u.symm,by simpa [Defects.answerFor,v] using w.symm⟩
  · exact .inr ⟨u.symm,by simpa [Defects.answerFor,v] using w.symm⟩

theorem preserved (x : Job) (full e a)
    (late : x.due.earlier x.frame.proposal.time=true)
    (regular : x.frame.intact=true) :
    review {x with delivered:=true} full e a =
    review {x with delivered:=false} full e a := by
  have off : x.frame.proposal.time.through x.due=false := by
    rw [Moment.before_iff] at late
    rw [←Bool.not_eq_true,Moment.through_iff]
    omega
  simp [review,valid,onTime,Defects.arrived,fact,initial,Defects.atDeadline,regular,off]



def pair (x : Job) (v : Defects.Reading) (full : Bool) (e : Defects.Link)
    (a f : Plea) (distinct : Evidence) : Option (Bond × Bond) := do
  if distinct != .yes || a.loss.id==f.loss.id || !x.due.earlier x.frame.proposal.time then none else
    let b ← review x full e a
    let c ← recover x v f.file f.loss f.party
    some (b,c)

theorem both (x v full e a f distinct b c) :
    pair x v full e a f distinct=some (b,c) ↔
    distinct=.yes ∧ a.loss.id≠f.loss.id ∧ x.due.earlier x.frame.proposal.time=true ∧
    review x full e a=some b ∧ recover x v f.file f.loss f.party=some c := by
  cases u : review x full e a <;> cases w : recover x v f.file f.loss f.party <;>
    simp [pair,u,w,Defects.if_result,and_assoc]
  repeat' first | split | simp_all
  intro a b c
  simp_all

end Dogma.Redress.Actors.Work.Missed
