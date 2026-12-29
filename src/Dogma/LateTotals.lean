import Dogma.LateSchedule
set_option autoImplicit false
namespace Dogma.Redress.Delay.Register.Schedule

def showAt (v m xs c) (es : List Request) :=
  let seen := visible m es
  if Trace.ordered seen then
    some (after m c seen,collect (allItems v m xs c seen))
  else none

theorem answer (v m xs c es u bs) :
    showAt v m xs c es=some (u,bs) ↔
    Trace.Admissible (visible m es) ∧ after m c (visible m es)=u ∧
    collect (allItems v m xs c (visible m es))=bs := by
  simp [showAt,Trace.ordered_iff,and_assoc]

theorem complete (v m xs c es u bs) (ok : showAt v m xs c es=some (u,bs)) (b) :
    b ∈ bs ↔ Has v m xs c (visible m es) b := by
  rw [← ((answer ..).mp ok).2.2,member,allItems_iff]

theorem uniqueKeys (v m xs c es u bs) (ok : showAt v m xs c es=some (u,bs)) :
    EventKeys.Unique (bs.map Bond.key) := by
  rw [← ((answer ..).mp ok).2.2]
  apply once
  intro b d p q
  exact same _ _ _ _ _ _ _ ((allItems_iff ..).mp p) ((allItems_iff ..).mp q)

theorem fileDate (m xs c es u bs) (ok : showAt .onRequest m xs c es=some (u,bs))
    (b) (row : b ∈ bs) :
    ∃ before e rest, visible m es=before++e::rest ∧
    ∃ y ∈ papersFor xs e, due (after m c before) m y=some b ∧
      due (after {m with cut:=e.time} c before) {m with cut:=e.time} y=some b := by
  obtain ⟨l,e,t,eq,y,h,r,s⟩ := (complete _ _ _ _ _ _ _ ok b).mp row
  refine ⟨l,e,t,eq,y,h,(due_iff ..).mpr r,?_⟩
  rw [← (oneLetter _ _ _ h).2.2.1]
  exact (due_iff ..).mpr (s rfl)

theorem earlierNow (m : File) (c : History) (es : List Request) :
    collect (scan .now m [] c es)=claims m (c m.cut) es := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
    change includeOnce (due (c m.cut) m e) (collect (scan .now m [] (earlier m c [e]) es))=_
    rw [ih]; rfl

theorem legacyItems (m c es) :
    collect (allItems .now m [] c es)=claims m c es := earlierNow m (fun _ => c) es

theorem previous (m c es) : showAt .now m [] c es=report m c es := by
  simp [showAt,report,legacyItems]

theorem calendar (v m xs c es) :
    (showAt v m xs c es).map Prod.fst=(report m c es).map Prod.fst := by
  cases q : Trace.ordered (visible m es) <;> simp [showAt,report,q]

theorem noAddition (m xs c es u bs bs')
    (d : showAt .onRequest m xs c es=some (u,bs))
    (n : showAt .now m xs c es=some (u,bs')) (b : Bond) (p : b ∈ bs) : b ∈ bs' := by
  obtain ⟨l,e,t,eq,y,h,r,_⟩ := fileDate _ _ _ _ _ _ d b p
  exact (complete _ _ _ _ _ _ _ n b).mpr ⟨l,e,t,eq,y,h,(due_iff ..).mp r,by simp⟩

namespace Trials
open Cases
open Fault.Trials (day)
open Delay.Trials (side left)
def second := {more with portion:=side 0,byNotice:=some 21}
def twoAmounts := {matter with papers:=[damage,second]}
def seeAt (v m links es) :=
  (showAt v m links basis es).map fun r => ((Delay.Trials.all.members.filter (fun i => openAt r.1 i m.cut)).length,r.2.map Bond.units)
def changed (k) := {Cases.one with time:=day k}
def laterFile := {twoAmounts with cut:=day 9}
def alone := {twoAmounts with scope:=.autonomous}
def early := {Cases.demand with time:=day 0}

theorem twoAmountsDue :
    seeAt .now twoAmounts [] [Cases.one]=some (1,[40]) ∧
    seeAt .now twoAmounts [(21,8)] [Cases.one]=some (1,[40,10]) ∧
    seeAt .now twoAmounts [(21,8),(21,7),(21,8)] [Cases.one]=some (1,[40,10]) ∧
    seeAt .now twoAmounts [(20,8)] [Cases.one]=some (1,[40]) ∧
    seeAt .now matter [(21,8)] [Cases.one]=some (1,[40]) ∧
    seeAt .now {twoAmounts with link:=.notice} [(21,8)] [Cases.one]=some (1,[40,10]) ∧
    seeAt .now {twoAmounts with link:=.notice,papers:=[damage,{second with byNotice:=some 22}]}
      [(21,8)] [Cases.one]=some (1,[40]) ∧
    seeAt .now twoAmounts [(21,8)] [Cases.one,Cases.one]=none ∧
    seeAt .now {twoAmounts with papers:=[damage,second,second]} [(21,8)] [Cases.one]=some (1,[40]) := by
  repeat' first | apply And.intro | rfl

theorem tooEarly :
    seeAt .onRequest twoAmounts [(21,8)] [Cases.one]=some (1,[]) ∧
    seeAt .onRequest laterFile [(21,8)] [changed 8]=some (1,[40,10]) ∧
    seeAt .now alone [(21,8)] [early]=some (2,[40,10]) ∧
    seeAt .onRequest alone [(21,8)] [early]=some (2,[]) ∧
    seeAt .onRequest alone [(21,8)] [{Cases.demand with time:=day 8}]=some (2,[40,10]) := by
  repeat' first | apply And.intro | rfl
def firstLater := {Cases.one with what:={Cases.one.what with invokes:=none,lost:={Cases.one.what.lost with observed:=day 9}}}
def middleAll := {Cases.two with uid:=23,what:={Cases.two.what with invokes:=none,portion:=side 2}}
def lastNow := {further with time:=day 8}
def listedThree := [firstLater,middleAll,lastNow]

def past (v l d) := seeAt v {matter with cut:=day d,link:=l} [] listedThree

theorem threeNotices (l : Link) :
    past .onRequest l 8=some (0,[]) ∧ past .onRequest l 9=some (0,[]) ∧
    past .now l 8=some (0,[]) ∧ past .now l 9=some (0,[10]) ∧
    seeAt .now laterFile [(21,8)] [changed 9]=some (1,[40,10]) := by
  cases l <;> repeat' first | apply And.intro | rfl
end Trials
end Dogma.Redress.Delay.Register.Schedule
