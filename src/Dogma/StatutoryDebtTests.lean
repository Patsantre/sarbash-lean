import Dogma.StatutoryDebt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace Dogma.ByLaw.Tests
open Obligations.StatutoryDebt
abbrev Proof := Obligations.ClaimTransfer.Statutory.Evidence
def day (n : Nat) : Assumption.Defence.Time := ⟨n,0⟩
def id : Ref Key Person := ⟨17,21,44,6,1,day 2⟩
def yes : Proof := .decided true (day 3)
def no : Proof := .decided false (day 3)
def record (g : Obligations.StatutoryDebt.Ground Key Person) : Case Key Person Nat :=
  {ref:=id,debt:=(Assumption.Defence.Tests.file .release).debt,
   ground:=g,establishedThrough:=day 10}
def test (f : Case Key Person Nat) (t := 5) (u := 10) :=
  (f.atTime (day t) (day u)).map fun o => (o.stage,o.holders.map Holder.person,o.effective)
def commission (a b : Proof) (key := 17) (e := yes) :=
  record (.commission e ⟨key,6,7,a,b⟩)
def take (survives : Proof) (cap : Nat) :=
  record (.inheritance yes survives yes [⟨7,yes,some cap⟩])
def estate (t cap other paid : Nat) : Option (List Nat) :=
  let c := {take yes cap with otherEstatePayments:=[⟨44,8,day 4,(7,other)⟩],journal:=[⟨21,9,day 6,.external ⟨7,1,8,paid,.principal⟩⟩]}
  match c.balance (day 5) (day 10) (fun _ n => n),c.balance (day t) (day 10) (fun _ n => n) with
  | .ok p,.ok q => do
    let a ← p.recoverable
    let b ← q.recoverable
    let u := other+(100-q.afterPayments)
    return [q.afterPayments,a,b,(consistent cap p.afterPayments other a &&
      consistent cap q.afterPayments u b && decide (other ≤ u)).toNat]
  | .ok _,.error .capacity => some [13,0,9,0,0,0]
  | _,_ => none

def special (vote : Nat) (law : ConsentRule Key) : Case Key Person Nat :=
  {record (.otherLaw 55 yes 7) with consent:=law,assents:=if vote=0 then [] else [⟨id,1,[7],day 4,day 4,vote==2⟩]}
def consent (t rule vote : Nat) : Option (List Nat) := do
  let c := special vote (if rule=1 then .required (.statute 55) true false else .ordinary)
  let .ok p := c.balance (day t) (day 10) (fun _ n => n) | none
  let [⟨who,1,.perform n⟩] := p.claims | none
  return [who,(p.effective.map Obligations.Surety.Moment.day).getD 0,(p.stage== .awaitingConsent).toNat,n]

theorem instructions :
    test (commission yes yes) = .ok (.passed,[7],some (day 2)) ∧
    test (commission yes yes 17 no) = .ok (.original,[6],none) ∧
    test (commission no yes) = .ok (.original,[6],none) ∧
    test (commission yes no) = .ok (.original,[6],none) ∧
    test (commission yes .pending) = .error .evidence ∧
    test (commission yes yes 18) = .ok (.original,[6],none) ∧
    test (commission yes yes) 2 2 = .error .evidence ∧
    test (record (.reorganization .division yes .unresolved)) = .error .identifySuccessor ∧
    test (record (.reorganization .merger yes (.single 7))) = .ok (.passed,[7],some (day 2)) ∧
    test (take no 70) = .ok (.personalDutyEnded,[],some (day 2)) := by
  repeat' first | apply And.intro | rfl

theorem terms :
    consent 5 0 1=some [7,2,0,100] ∧ consent 5 1 1=some [6,0,1,100] ∧
    consent 5 1 2=some [7,4,0,100] ∧ consent 2 1 2=some [6,0,1,100] ∧
    test (special 2 (.required (.nature 56) true true)) 2 = .ok (.passed,[7],some (day 2)) ∧
    test (special 2 (.required (.nature 56) true false)) 2 = .ok (.awaitingConsent,[6],none) ∧
    test (special 0 (.required (.nature 56) false false)) 5 = .ok (.awaitingConsent,[],none) := by
  repeat' first | apply And.intro | rfl

theorem limits :
    estate 6 70 20 10=some [90,50,40,1] ∧
    estate 6 70 60 10=some [90,10,0,1] ∧
    estate 6 70 60 11=some [13,0,9,0,0,0] ∧
    amount 1 1 1=.ok 0 ∧ amount 1 1 0=.ok 1 ∧
    ¬ ∃ u v, u ≤ v ∧ amount 1 1 u=.ok 0 ∧ amount 1 1 v=.ok 1 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  rintro ⟨u,v,ok⟩
  have h := noRevival 1 1 1 0 1 u v (Nat.le_refl _) ok
  omega
def insolvent : Order := ⟨17,6,7,.yes,.yes,.yes⟩
def price : Bond := ⟨1,17,3,.agreement,8,6,.doAct,.money 1,100⟩
def work : Bond := ⟨2,17,3,.agreement,6,8,.doAct,.work 8,1⟩

theorem twoDirections :
    (applyTo insolvent price .avoidDistortion).map (·.creditor)=some 7 ∧
    (applyTo insolvent work .maintainRisk).map (·.debtor)=some 7 ∧
    effect {insolvent with principal:=6} price .mitigateRisk=.contradiction ∧
    effect insolvent {price with debtor:=6} .mitigateRisk=.contradiction ∧
    effect {insolvent with principal:=8} price .mitigateRisk=.needFacts ∧
    effect {insolvent with principal:=8} work .mitigateRisk=.needFacts ∧
    effect {insolvent with insolvency:=.unknown} price .mitigateRisk=.needFacts ∧
    effect {insolvent with follows:=.no} price .mitigateRisk=.kept ∧
    effect insolvent {price with deal:=18} .mitigateRisk=.kept := by decide
theorem noShift :
    effect {insolvent with insolvency:=.unknown,follows:=.no} work .mitigateRisk=.kept ∧
    test (commission yes no 17 .pending) = .error .evidence ∧
    effect {insolvent with principal:=8,follows:=.no} work .mitigateRisk=.needFacts ∧
    test (record (.commission yes ⟨17,6,1,yes,no⟩)) = .ok (.original,[6],none) := by
  repeat' first | apply And.intro | rfl
end Dogma.ByLaw.Tests
