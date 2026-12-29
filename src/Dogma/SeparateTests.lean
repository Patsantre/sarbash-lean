import Dogma.SeparateAnswers
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)
open SecondLook (Primary Coherent)

def grounds (i : Integrated.Request) (f : Frame) (m : Model.Recourse) :=
  (f.book.answer.principal.book.lookup m.source).map fun x =>
    i.input.evidence.status x.event m.path



def doubts (v i s q) :=
  (study v i s q).2.map fun w =>
    w.situations.map fun a => a.2.toOption.map fun rows =>
      rows.map fun j => j.unexplained.map fun m => (m,grounds i w.sheet m)

theorem supported {v i s q f ys u} (h : Published v i s q f ys u)
    {m : Model.Recourse} (k : m ∈ assigned i f q u.course) :
    grounds i f m = some .supported := by
  have g := ((side_iff ..).mp k).2
  have a := ((criterion ..).mp h).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,j⟩ := authorized a g
  obtain ⟨_,_,_,_,_,b,_,_,_,_,e⟩ := a.2.2.1.1
  simp only [e] at j
  simp [grounds,g.1,g.2.1,b,j]

namespace Trials
open SecondLook.Trials (build pay debit demand reg regIDs mixQ mix priorCost otherFault demandQ)
def ownChange (n : Nat) (b : Option Bool := some true) (a : Option Bool := some false)
    (m : Nat := 0) :=
  build ([pay 10 2 1 170,pay 20 4 1 100,pay 25 4 1 60] ++ reg ++
    (if n = 0 then [] else [pay 58 1 2 n]) ++ (if m = 0 then [] else [pay 61 1 2 m]))
    (regIDs ++ (if n = 0 then [] else [debit 58 10 .refund]) ++
      (if m = 0 then [] else [debit 61 10 .refund])) [demand 100] [] a b 160

def exampleAt (i : Integrated.Request) (q := mixQ) :=
  (report .separate i SecondLook.Trials.letters q).map fun x =>
    x.2.map fun y => (y.paidToDebtor,y.excessLeft,y.separate.map Model.Recourse.payment,y.result.1,
      y.result.2.map fun z => (z.detail.cost.id,z.detail.allowed,z.detail.selected,z.detail.effect))
def objections (i : Integrated.Request) :=
  (study .separate i SecondLook.Trials.letters mixQ).2.map fun w =>
    w.situations.map fun y => y.2.toOption.map fun vs =>
      vs.map fun r => r.unexplained.map Model.Recourse.payment

def modifyOwn (g : Option Bool) (i : Integrated.Request) : Integrated.Request :=
  let old := i.base.facts
  let f := {old with grounds:=fun j => if j = 10 then some ⟨1,0,{refund:=g,surety:=some true}⟩ else old.grounds j}
  {i with base:={i.base with facts:=f}}

def used : Nat × Rights × Option Path × Consequence :=
  (20,⟨false,true⟩,some .repeatRegress,.retention)
def openCost : Nat × Rights × Option Path × Consequence :=
  (25,⟨true,true⟩,none,.regular .unchosen)
def two := [used,openCost]

theorem lostOpenCost :
    SecondLook.Trials.notes (ownChange 5) mixQ = some [some []] ∧
    exampleAt (ownChange 0) = some [(0,10,[],[.repeatRegress],two)] ∧
    exampleAt (ownChange 5) = some [(5,5,[58],[.repeatRegress],two)] ∧
    exampleAt (ownChange 5 (m:=5)) = some [(10,0,[58,61],[.repeatRegress],two)] ∧
    exampleAt (ownChange 5 (m:=6)) = none ∧ exampleAt (ownChange 11) = none := by
  repeat' first | apply And.intro | rfl

theorem otherGround :
    exampleAt (modifyOwn none (ownChange 5)) = some [] ∧
    exampleAt (modifyOwn (some false) (ownChange 5)) = some [] ∧
    doubts .separate (modifyOwn none (ownChange 5)) SecondLook.Trials.letters mixQ =
      some [some [[(debit 58 10 .refund,some .unknown)]]] ∧
    doubts .separate (modifyOwn (some false) (ownChange 5)) SecondLook.Trials.letters mixQ =
      some [some [[(debit 58 10 .refund,some .excluded)]]] ∧
    objections (ownChange 5 none) = some [some [[58],[58]]] ∧
    exampleAt (otherFault false) demandQ = some [] := by
  repeat' first | apply And.intro | rfl

theorem earlier :
    exampleAt (ownChange 5 (a:=some true)) = some [(5,5,[58],[.repeatRegress],
      [(20,⟨true,true⟩,some .repeatRegress,.regular (.due 2 1 100 100)),openCost])] ∧
    exampleAt mix = some [(0,0,[],[.repeatRegress],
      [used,(25,⟨true,true⟩,some .repeatRegress,.regular (.due 2 1 60 43))])] := ⟨rfl,rfl⟩
end Trials

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
