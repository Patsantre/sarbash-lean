import Dogma.GuaranteeReason
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.Guarantee.Pause



def realDeadline (g : Grounded) (r : Reason) (m : Letter) (v : Review.Span)
    (cal : Obligations.PerformanceTerm.Calendar) (clause : Option Nat) (close : Nat) :=
  fitsWindow g v cal clause && g.bound.pos==close && inTime g r m

theorem realDeadline_iff (g r m v cal clause close) : realDeadline g r m v cal clause close=true ↔
    (∃ d, Review.window v cal clause g.arrival.day=some d ∧ d.last=g.bound.day) ∧
    g.bound.pos=close ∧ real g=true ∧ notified g.who g.arrival g.bound m=true ∧
    g.learned.through m.time=true ∧ r=g.reason := by
  simp [realDeadline,lastDay,exactNotice,and_assoc]

theorem ordered (a s p c l h who n) (j : exposure a s p c l h=.grounds [1,who,n]) :
    running s s.start=true ∧ who≠a.issuer ∧
    (who=a.named ∨ who=a.principal) ∧ 0<l ∧ c=some true ∧ n=l-h := by
  obtain ⟨u,_,_,g,b,_,d,rfl,m⟩ := (restricted ..).mp j
  obtain ⟨i,r,_,_,w⟩ := (realPause_iff ..).mp u
  refine ⟨?_,?_,g,b,d,m⟩
  · have z : s.start.earlier (resume s)=true := by
      simp [resume,Moment.before_iff]
      omega
    cases t : s.release with
    | none => simp [running,Moment.through,t,z,Option.all]
    | some k => simp [running,Moment.through,t,z,Option.all,w k t]
  · rcases g with rfl|rfl <;> exact Ne.symm (by assumption)

def changedEnd (t : Moment) := exposure parties {pause with grounds:=[],release:=some t} 3 (some true) 20 0
theorem possibleStart :
    changedEnd ⟨33,1⟩=.inconsistent ∧ changedEnd ⟨33,2⟩=.inconsistent ∧
    changedEnd ⟨33,3⟩=.grounds [1,3,20] ∧
    exposure {parties with named:=2} {pause with grounds:=[]} 2 (some true) 20 0=.inconsistent ∧
    exposure {parties with principal:=2} {pause with grounds:=[]} 2 (some true) 20 0=.inconsistent ∧
    exposure {parties with principal:=3} {pause with grounds:=[]} 3 (some true) 20 0=.inconsistent ∧
    exposure parties {pause with grounds:=[],duration:=0} 3 (some true) 20 0=.inconsistent ∧
    exposure parties {pause with grounds:=[]} 1 (some true) 20 7=.grounds [1,1,13] ∧
    exposure parties {pause with grounds:=[]} 1 none 20 0=.grounds [2,0,0] ∧
    exposure parties {pause with duration:=8} 3 (some true) 20 0=.separateDuration := by decide

def notifiedAt (g : Grounded) (d : Nat) (n : Option Nat) :=
  realDeadline g .annex (issue 3 d) .different {} n 9
theorem reports :
    inTime {omission with bound:=⟨8,1⟩} .annex (issue 3 8)=true ∧
    notifiedAt {omission with bound:=⟨8,1⟩} 8 none=false ∧
    notifiedAt {omission with bound:=⟨8,9⟩} 8 none=false ∧
    notifiedAt {omission with bound:=⟨8,9⟩} 8 (some 8)=true ∧
    notifiedAt {omission with learned:=⟨5,1⟩} 5 none=true ∧
    notifiedAt {omission with learned:=⟨5,2⟩} 5 none=false := by decide
end Dogma.Guarantee.Pause
