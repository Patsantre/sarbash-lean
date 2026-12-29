import Dogma.JoinedTrials
set_option autoImplicit false
namespace Dogma.Joined

theorem bothDebts (f : Events) (p : Plan) (a : Answer)
    (h : (p,a) ∈ (Public.evaluate (.joined f) : Report).answers) :
    a.credited+a.used+a.terminated=f.principal.amount ∧
    a.used+a.counterTerminated=f.other.amount ∧ a.counterTerminated=a.counterLeft ∧
    a.principalLeft=0 ∧ a.counterAfter=0 ∧ a.used≤a.ifServed ∧
    (0<a.preserved → f.InTime ∧ 0<a.secured) ∧
    a.credited+a.used+a.preserved≤f.principal.amount := by
  obtain ⟨g,_,r⟩ := (Public.complete f p a).mp h
  obtain rfl := f.complete g p a r
  obtain ⟨_,u,_,limit,_,_,v⟩ := f.allChapters _ _ h
  refine ⟨u,(f.sameClosure g p).2.2.2,?_,rfl,rfl,limit,
    (f.limits g p).2.2.2.mp,v⟩
  exact congrArg (fun x : Option Nat => x.getD 0) (f.anotherSide g p)

theorem withoutEvidence (f : Events) (k : f.other.retained=.unknown) :
    (review f).answers=[] ∧ (review f).facts.cash=f.cash := by
  constructor
  · apply (retained f).2.mpr
    intro h
    have e := (f.supported.mp h).2.2.2.2.2.2.1
    rw [k] at e
    cases e
  · rfl

namespace Story
open Archive

def shift := {story with other:={story.other with term:=.demand}}
def shiftNotice := {shift with sale:={shift.sale with arrived:=step 3}}

set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

theorem isolated :
    earlier shift=earlier shiftNotice ∧
    previous shift Revision.Integrated.strict=.ok 70 ∧
    previous shiftNotice Revision.Integrated.strict=.ok 70 ∧
    response shift=some first ∧ response shiftNotice=some lost ∧
    first.used=lost.used ∧ first.credited≠lost.credited ∧
    first.receivedMoney=lost.receivedMoney := by
  repeat' first | apply And.intro | rfl | decide

theorem visibleSplit :
    ∀ x, x ∈ [40,50] → (∃ r ∈ story.rows,r.2.secured=x) ∧
      (∃ r ∈ story.rows,r.2.preserved=x) ∧
      (∀ y, story.compatible x y=true → x=y) := by
  intro x ok
  have e : ∀ y, story.compatible x y=true → x=y := by
    intro y m
    by_cases u : x=y
    · exact u
    · have v := story.cannotMix x y ((story.timely free).mp rfl) (Nat.le_refl _) u
      rw [v] at m;cases m
  have a : (free,first) ∈ story.rows := witnesses.1
  have b : (covered,second) ∈ story.rows := witnesses.2.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl|rfl
  · exact ⟨⟨_,b,rfl⟩,⟨_,b,rfl⟩,e⟩
  · exact ⟨⟨_,a,rfl⟩,⟨_,a,rfl⟩,e⟩
end Story
end Dogma.Joined
