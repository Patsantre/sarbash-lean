import Dogma.GuaranteeSettleTests
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000

namespace Dogma.Guarantee.Settlement.CopyTests
open Guarantee.Call Guarantee.Review Trial

def written : Intake.Dispatch := ⟨bank400,prescribed,Sent.send .dispatched 1,.prohibited,none⟩

def nominal (g : Undertaking) (d : Moment) (x := written) :=
  Intake.checked x g prescribed silent d
def decideFor (p : File) (f : Request := amended) :=
  report p f Recourse.order Recourse.time silent (fun _ => false)

def packet (atTime : Time) :=
  {amended with main:={amended.main with sent:=atTime,delivery:=.received ⟨atTime.day,atTime.withinDay+1⟩}}
def presentAt (atTime : Time) :=
  decideFor {main fixed with filed:=atTime} (packet atTime)

theorem early :
    nominal bank400 ⟨1,3⟩=some .outside ∧
    Intake.inspect bankDoc Intake.sent ⟨1,3⟩=.outside ∧
    book prescribed 20 (packet ⟨1,3⟩) 11=.ok .outsidePeriod ∧
    (presentAt ⟨1,3⟩).1=some Recourse.order ∧
    (presentAt ⟨1,3⟩).2=.error .notEstablished ∧
    (presentAt ⟨2,0⟩).2=.error .notEstablished ∧
    (presentAt ⟨2,1⟩).2=.ok (0,0,100) ∧
    (presentAt ⟨2,2⟩).2=.ok (0,0,100) := by
  repeat' first | apply And.intro | rfl

def textAt (x : Intake.Dispatch) :=
  (decideFor {main (.fixed 400) with dispatched:=some x}).2

theorem outward :
    nominal bank400 ⟨2,1⟩=some (.nominal 400) ∧
    textAt written=.ok (300,0,100) ∧
    textAt {written with step:=Sent.send .prepared 1}=.error .notEstablished ∧
    textAt {written with step:=Sent.send .dispatched 8}=.error .notEstablished ∧
    textAt {written with step:=Sent.send .handedOver 2}=.ok (300,0,100) ∧
    textAt {written with step:={written.step with document:=6}}=.error .notEstablished ∧
    textAt {written with step:={written.step with verified:=false}}=.error .notEstablished ∧
    textAt {written with step:={written.step with sender:=8}}=.error .notEstablished ∧
    textAt {written with step:={written.step with atTime:=⟨1,1⟩}}=.error .notEstablished ∧
    textAt {written with filing:={}}=.error .notEstablished := by
  repeat' first | apply And.intro | rfl

def other := {bank400 with quantity:=.fixed 401}

theorem exactEdition :
    nominal other ⟨3,1⟩=none ∧ nominal other ⟨3,1⟩ {written with text:=other}=some (.nominal 401) ∧
    nominal {bank400 with trigger:=15} ⟨3,1⟩=none ∧
    nominal {bank400 with secured:=17} ⟨3,1⟩=none ∧
    nominal {bank400 with last:=21} ⟨3,1⟩=none ∧
    nominal {bank400 with quantity:=.add (.fixed 399) (.fixed 1)} ⟨3,1⟩=none ∧
    (decideFor {main (.fixed 401) with dispatched:=some written}).2=.error .notEstablished ∧
    (decideFor {main (.fixed 401) with dispatched:=none}).2=.error .notEstablished ∧
    (decideFor (main (.fixed 401))).2=.ok (301,0,100) := by
  repeat' first | apply And.intro | rfl

def cancel (x y : Key) :=
  (Obligations.IndependentGuarantee.Quantity.subtract
    (.add (.observed x) (.fixed 101)) (.add (.observed y) (.fixed 1)))

theorem correlated (d k : Nat) :
    resolve silent d (cancel k k)=some 100 ∧ Determined silent d (cancel k k) 100 := by
  have h : resolve silent d (cancel k k)=some 100 := by
    simp [resolve, silent, cancel, Obligations.IndependentGuarantee.Quantity.eval, simplify, minusSums, minus]
  exact ⟨h,sound h⟩

theorem swaps :
    Trial.test (cancel 7 7)=.ok (0,0,100) ∧
    Trial.test (cancel 7 8)=.error .noCalculation ∧
    resolve silent 2 (.subtract (.add (.fixed 101) (.observed 7)) (.add (.observed 7) (.fixed 1)))=some 100 ∧
    resolve silent 2 (.subtract (.add (.fixed 101) (.observed 7)) (.add (.fixed 1) (.observed 7)))=some 100 ∧
    resolve silent 2 (.subtract (.add (.observed 7) (.fixed 1)) (.add (.fixed 101) (.observed 7)))=some 0 := by
  repeat' first | apply And.intro | rfl

def variableDate (i k : Nat) :=
  let p := main (cancel 7 7)
  let issued := p.dispatched.map fun d => {d with since:=some i}
  (decideFor {p with
    since:=some k,dispatched:=issued,stamps:=[{old with dated:=8},{Unified.eight with dated:=8}]}).2

theorem recordDate :
    variableDate 8 8=.ok (0,0,100) ∧ variableDate 9 8=.error .notEstablished ∧
    variableDate 8 9=.error .notEstablished ∧ variableDate 9 9=.error .rejected := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Settlement.CopyTests
