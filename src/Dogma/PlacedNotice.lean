import Dogma.RepeatPositions
import Dogma.ReadingTrials
set_option autoImplicit false
namespace Dogma.Public
open Revision Repeat Repeat.Positions

def Realizable (z : Integrated.Report) (s : Supplement) (e : Episode) (w : Facts) :=
  Extends (originalFile z s e.obligation e.second) w ∧
    CanPlace (instant e.obligation.paid) (instant e.second) s.dispatch s.delivery w

theorem placedPath (i : Integrated.Request) (s : Supplement) (t : Moment)
    (q : Common.Plan) (rs : List Pathway.Step) (d : Pathway.Dossier)
    (ok : evaluate (.pathway i s t q rs)=some d) :
    ∃ z, Integrated.Recorded i z ∧ z.passes Integrated.strict=true ∧
      extract z s=.ok d.basis.history.e ∧
      ∀ w p r, Pathway.Review.mk w p r ∈ d.versions ↔
        Realizable z s d.basis.history.e w ∧ MayClaim q.notice w p ∧
        Pathway.execute d.basis t q p (Pathway.initial d.basis) rs=r := by
  obtain ⟨_,entry,_,res⟩ := (afterOutlay ..).mp ok
  obtain ⟨z,e,h,g,x,_,b⟩ := (Pathway.start_iff ..).mp entry
  have y : extract z s=.ok d.basis.history.e := by rw [b]; exact x
  refine ⟨z,h,g,y,?_⟩
  intro w p r
  rw [res,Pathway.runs_iff,actual _ _ _ y]
  rfl

theorem placedCommon (i : Integrated.Request) (v : Integrated.Policy) (s : Supplement)
    (q : Common.Plan) (a : Common.Result) (ok : evaluate (.common i v s q)=.ok (.ok a)) :
    ∃ z, Integrated.Recorded i z ∧ z.passes v=true ∧ extract z s=.ok a.history.e ∧
      ∀ w p r, Common.Row.mk w p r ∈ a.answers ↔
        a.history.e.act≠.conflict ∧ Realizable z s a.history.e w ∧
        MayClaim q.notice w p ∧ Common.assess a.history q p=r := by
  obtain ⟨z,e,h,g,x,b,_,res⟩ := (oneHistory ..).mp ok
  have y : extract z s=.ok a.history.e := by rw [b]; exact x
  refine ⟨z,h,g,y,?_⟩
  intro w p r
  rw [res,Common.rows_iff,actual _ _ _ y]
  rfl
end Dogma.Public

namespace Dogma.Repeat.Positions.Tests
open Pathway Pathway.Tests Common Dogma.Pilot
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def menu (i : Revision.Integrated.Request) (s : Supplement) (q : Plan) :=
  (Public.evaluate (.pathway i s ⟨4,6⟩ q [one]) : Option Dossier).map fun d =>
    d.versions.map fun v => (v.facts.sent,v.facts.delivered,v.result.toOption.map (·.h.actual.paid))

def ifGot (n : Nat) :=
  menu (dossier (some true) (some false))
    {quiet with dispatch:=.unknown,delivery:=.made ⟨3,n⟩ .no}
    {receiptOnly with notice:=⟨.dispatch,.literal⟩}

def ifSent (n : Nat) :=
  menu (dossier none (some false))
    {quiet with dispatch:=.made ⟨4,n⟩ .no,delivery:=.unknown} receiptOnly

theorem publicGaps :
    ifGot 4=some [] ∧ ifGot 5=some [(true,true,some 1),(true,true,none)] ∧
    ifSent 3=some [(true,false,some 1)] ∧
    ifSent 2=some [(true,false,some 1),(true,true,none),(true,true,none)] ∧
    ifSent 4=some [] := by
  repeat' first | apply And.intro | rfl

theorem twoUnknown :
    room ⟨4,1⟩ ⟨4,2⟩ .unknown=false ∧ room ⟨4,1⟩ ⟨4,3⟩ .unknown=true ∧
    both ⟨4,1⟩ ⟨4,3⟩ .unknown .unknown=false ∧ both ⟨4,1⟩ ⟨4,4⟩ .unknown .unknown=true ∧
    both ⟨4,999⟩ ⟨5,0⟩ .unknown .unknown=true ∧
    both ⟨4,1⟩ ⟨5,0⟩ .absent .unknown=false := by
  repeat' first | apply And.intro | rfl
def shifted (n : Nat) :=
  let i := dossier none (some false)
  let b := i.base.story
  let es := b.raw.events.map fun e => if e.id=3 then {e with day:=4,order:=n} else e
  {i with base:={i.base with story:={b with raw:={b.raw with events:=es}}}}

def unknownBoth : Supplement := {quiet with dispatch:=.unknown,delivery:=.unknown}
def shiftCheck (n : Nat) :=
  let i := shifted n
  ((menu i unknownBoth receiptOnly).map List.length,check i unknownBoth context,
    check i unknownBoth ⟨.dispatch,.literal⟩)

theorem adjacent :
    shiftCheck 3=(some 1,some .yes,some .yes) ∧
    shiftCheck 2=(some 3,some .yes,some .unknown) ∧
    shiftCheck 1=(some 7,some .unknown,some .unknown) := by
  repeat' first | apply And.intro | rfl

def lateCheck (s : Repeat.Step) (n : Nat) :=
  menu (dossier none (some false)) {quiet with dispatch:=s,delivery:=.made ⟨4,n⟩ .no} receiptOnly

theorem afterPayment :
    lateCheck .absent 5=some [] ∧ lateCheck .absent 6=some [(false,false,some 1)] ∧
    lateCheck .unknown 5=some [(true,false,some 1),(true,false,some 1)] ∧
    lateCheck .unknown 6=some [(false,false,some 1),(true,false,some 1),(true,false,some 1)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Repeat.Positions.Tests
