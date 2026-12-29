import Dogma.JoinedPayPrior
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 8500000
namespace Dogma.Joined.Payments
open Cession Offset
namespace Trial
open Story (step story setoff free covered)

def root := {story with
  letter:=setoff 20 (some (step 10))
  court:={story.court with filed:=step 12}
  closing:={story.closing with when:=step 13,known:=step 13}}
def extra (t n : Nat) (toWhom := 3) (i := 8) : Item Delivery :=
  ⟨i,41,step t,⟨11,1,toWhom,.money 7,n⟩⟩
def more (t n : Nat) : File := ⟨root,[extra t n]⟩
def missed : File := ⟨{root with letter:=setoff 20 none},[extra 9 60]⟩
def atOld (t : Nat) : File :=
  ⟨{root with sale:={root.sale with arrived:=step 6}},[extra t 20 2]⟩
def askLate : File := ⟨{root with court:={root.court with filed:=step 14}},[extra 11 5]⟩

def select (b : File) (p : Plan := free) :=
  if b.original.gate=.ready ∧ inside b=true ∧ b.original.other.noBar.allows p.noBar=true
  then some (result b p) else none

theorem select_iff (b p y) :
    select b p=some y ↔ (p,y) ∈ (run b).answers := by
  rw [run_iff,←ready]
  unfold select
  split
  · rename_i h
    have g := (ready b).mp ⟨h.1,h.2.1⟩
    rw [Option.some.injEq,result_iff _ g]
    exact ⟨fun l => ⟨⟨h.1,h.2.1⟩,h.2.2,l⟩,fun k => k.2.2⟩
  · rename_i k
    exact iff_of_false (by decide) fun w => k ⟨w.1.1,w.1.2,w.2.1⟩

def amounts (b : File) (p : Plan := free) :=
  (select b p).map fun y =>
    (taken y.firstPart.entries,y.setoff.available,y.setoff.used,taken y.secondPart.entries,
      idle y.firstPart.entries+idle y.secondPart.entries,y.written,y.ended,y.preserved)
def money (b : File) :=
  (select b).map fun y =>
    (y.firstPart.entries ++ y.secondPart.entries).map fun r =>
      (r.actual.uid,r.actual.time.pos,r.actual.what.recipient,r.actual.what.units,
        r.addressed,r.used,r.unapplied)

theorem atReceipt :
    amounts (more 9 60)=some (90,10,10,0,0,0,10,0) ∧
    amounts (more 11 60)=some (30,20,20,50,10,0,0,0) ∧
    money (more 11 60)=some [(5,4,2,30,true,30,0),(8,11,3,60,true,50,10)] ∧
    amounts missed=some (30,20,0,60,0,10,20,10) ∧
    (run (more 11 60)).answers.length=6 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem atNotice :
    amounts (atOld 5)=some (50,20,20,0,0,30,0,30) ∧
    amounts (atOld 7)=some (30,20,20,0,20,50,0,50) ∧
    money (atOld 7)=some [(5,4,2,30,true,30,0),(8,7,2,20,false,0,20)] ∧
    amounts (more 11 5) free=some (30,20,20,5,0,45,0,45) ∧
    amounts (more 11 5) covered=some (30,20,20,5,0,45,0,40) ∧
    amounts askLate=some (30,20,20,5,0,45,0,0) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def foreignKey := {extra 11 5 with what:={(extra 11 5).what with forKey:=12}}
def wrongParty := {extra 11 5 with what:={(extra 11 5).what with giver:=2}}

theorem traps :
    (run ⟨root,[extra 9 3,extra 11 4]⟩).answers=[] ∧
    (run ⟨root,[extra 11 3,extra 9 4 3 9]⟩).answers=[] ∧
    (run ⟨root,[extra 11 3 3 5]⟩).answers=[] ∧
    (run ⟨root,[extra 10 3]⟩).answers=[] ∧ (run ⟨root,[extra 8 3]⟩).answers=[] ∧
    (run ⟨root,[extra 12 3]⟩).answers=[] ∧ (run ⟨root,[wrongParty]⟩).answers=[] ∧
    money ⟨root,[foreignKey]⟩=some [(5,4,2,30,true,30,0),(8,11,3,5,false,0,5)] ∧
    amounts ⟨root,[extra 9 3,extra 11 4 3 9]⟩=some (33,20,20,4,0,43,0,43) := by
  repeat' first | apply And.intro | rfl

def separate := more 11 5
def mixed := {result separate free with preserved:=(result separate covered).preserved}

theorem oneCourse :
    (free,result separate free) ∈ (run separate).answers ∧
    (covered,result separate covered) ∈ (run separate).answers ∧
    (free,mixed) ∉ (run separate).answers ∧
    (covered,mixed) ∉ (run separate).answers := by
  have a : (free,result separate free) ∈ (run separate).answers :=
    (select_iff _ _ _).mp rfl
  have b : (covered,result separate covered) ∈ (run separate).answers :=
    (select_iff _ _ _).mp rfl
  refine ⟨a,b,fun h => ?_,fun h => ?_⟩
  · have bad : (45:Nat)=40 := congrArg Conclusion.preserved (uniquePlan _ _ _ _ a h)
    cases bad
  · have bad : (40:Nat)=45 := congrArg (fun y : Conclusion => y.secondPart.balance.secured)
      (uniquePlan _ _ _ _ b h)
    cases bad

end Trial

end Dogma.Joined.Payments
