import Dogma.AstreinteKeep
import Dogma.AstreinteGrace
import Dogma.Defects



set_option autoImplicit false
set_option maxHeartbeats 5300000
namespace Dogma.Redress.Nature.Choice.Act.Execution

def honors (r : Record) (y : Receipt) :=
  fulfills r y && (y.mode==ModeOfReceipt.voluntary || tangible r.x.case.suit.obligation.object)

def accepted (p c) (r : Record) (t : Moment) :=
  let f := r.x.case
  allowed p c r.x r.award && f.date.through t &&
  f.suit.completed==none && f.suit.closed==none &&
  (r.award==0 || f.date.through (start r)) &&
  r.effective.all (fun d => f.date.through d && (r.award==0 || d.through (start r))) &&
  r.delivered.all (honors r)

def Execution (p c) (r : Record) (t : Moment) :=
  let f := r.x.case
  Permitted p c r.x r.award ∧ f.date.through t=true ∧
  f.suit.completed=none ∧ f.suit.closed=none ∧
  (r.award=0 ∨ f.date.through (start r)=true) ∧
  (∀ d,r.effective=some d → f.date.through d=true ∧ (r.award=0 ∨ d.through (start r)=true)) ∧
  ∀ y,r.delivered=some y → Fulfilled r y ∧
    (y.mode=.voluntary ∨ tangible f.suit.obligation.object=true)

theorem valid (p c r t) : accepted p c r t=true ↔ Execution p c r t := by
  cases e : r.effective <;> cases g : r.delivered <;>
    simp [accepted,Execution,honors,text,e,g,Option.all,receipt,and_assoc]

theorem formerly (p c r t) :
    Proper p c r t ↔ Execution p c r t ∧ tangible r.x.case.suit.obligation.object=true := by
  by_cases h : tangible r.x.case.suit.obligation.object=true
  · simp [Proper,Execution,h]
  simp [Proper,h]

def examine (p c r t) :=
  if accepted p c r t then some (finalAt r t,openAt r t,receiptAt r t,due r t) else none

theorem observation (p c r t a b m n) : examine p c r t=some (a,b,m,n) ↔
    Execution p c r t ∧ finalAt r t=a ∧ openAt r t=b ∧ receiptAt r t=m ∧
    ∃ k,OpenDays r t k ∧ r.award*k=n := by
  simp [examine,valid,←owed,and_assoc]

theorem awaiting (p c r t) : (∃ n,examine p c r t=some (true,true,none,n)) ↔
    Execution p c r t ∧ (∃ u,r.effective=some u ∧ u.through t=true) ∧
    ∀ y,r.delivered=some y → y.e.time.through t=false := by
  rw [←expected]
  have k : openAt r t=true ↔ finalAt r t=true ∧ receiptAt r t=none := by
    cases h : receiptAt r t <;> simp [openAt,h]
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨x,_,z,_⟩ := (observation ..).mp h
    exact ⟨x,z⟩
  rintro ⟨x,z⟩
  obtain ⟨a,m⟩ := k.mp z
  exact ⟨due r t,(observation ..).mpr ⟨x,a,z,m,(owed ..).mp rfl⟩⟩

theorem voluntary (p c r t a b m n) (h : examine p c r t=some (a,b,some m,n))
    (w : tangible r.x.case.suit.obligation.object=false) :
    m=.voluntary ∧ ∃ y,r.delivered=some y ∧ y.e.time.through t=true ∧ Fulfilled r y := by
  obtain ⟨q,_,_,z,_⟩ := (observation ..).mp h
  obtain ⟨y,i,s,rfl⟩ := (actual ..).mp z
  obtain ⟨l,j⟩ := q.2.2.2.2.2.2 y i
  exact ⟨j.resolve_right (by simp [w]),y,i,s,l⟩

theorem permitted (p c r t) (h : Execution p c r t) :
    accepts p r.x.case.suit r.x.case.date .money=true ∧
    accepts p r.x.case.suit r.x.case.date .force=false := by
  exact ⟨(economic ..).mpr ⟨h.1.1.2.2.2.1,h.1.1.2.2.1⟩,nonviolent ..⟩

theorem extension (p c r t x) :
    observe p c r t=some x ↔ examine p c r t=some x ∧
      tangible r.x.case.suit.obligation.object=true := by
  simp [observe,examine,Defects.if_result,coherent,valid,formerly,and_assoc,and_left_comm,and_comm]

theorem noFee (p c r t d) (h : r.award=0) :
    examine p c (move r d) t=examine p c r t ∧ due r t=0 := by
  have u : accepted p c (move r d) t=accepted p c r t := by
    simp [accepted,move,h,allowed]
    rfl
  refine ⟨?_,by simp [due,h]⟩
  simp only [examine,u]
  have e : due (move r d) t=due r t := by simp [due,move,h]
  rw [e]
  rfl

end Dogma.Redress.Nature.Choice.Act.Execution
