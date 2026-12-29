import Dogma.SuretyThreePartsHistory
import Dogma.PrincipalCapColumn

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

namespace Dogma.Personal.Routes.JointPrincipal.Caption.SuretyThreeParts.Tests
open Promise.Portfolio



def c3 : Credit :=
  let c := PrincipalCap.Cases.credit
  {c with deed := {c.deed with covers := fun _ => true}}
def b3 : Articles.Bill := ⟨PrincipalCap.Cases.big.packet.debt.file,⟨70,1,0,29,0⟩⟩
def a : Input := ⟨c3,b3,80,PrincipalCap.Cases.big.packet.due,.no⟩
def cut : Moment := ⟨8,3⟩
def full : Sum3 := ⟨70,1,29⟩
def atCap : Sum3 := ⟨50,1,29⟩
def over : Sum3 := ⟨50,1,30⟩
def twenty : Sum3 := ⟨20,0,0⟩
def penny : Sum3 := ⟨1,0,0⟩
def rate : Sum3 := ⟨0,1,0⟩
def loss : Sum3 := ⟨0,0,1⟩
def line (day : Nat) (act : Act) : Entry := ⟨200+day,83,⟨day,2⟩,act⟩
def wd (x : Sum3) : Tape.Writ := ⟨10,12,31,5,x.amount⟩
def wp (x : Sum3) : Tape.Writ := ⟨10,13,47,5,x.amount⟩
def together (x y : Sum3) := line 5 (.both (wd x) x (wp y) y)
def fromD (day : Nat) (x : Sum3) :=
  line day (.pay .debtor 601 ⟨31,12,10,.money 5,x.amount⟩ x)
def fromP (day : Nat) (x : Sum3) (key := 47) (payer := 13) (payee := 10) (ref := 602) :=
  line day (.pay .surety ref ⟨key,payer,payee,.money 5,x.amount⟩ x)
def oldTotal (f : Input) := (PrincipalCap.calculate f.old pool cut []).map fun z => z.jointLimit
def stats (f : Input) (es : List Entry) :=
  (calculate f cut es).map fun r =>
    (r.now.due,r.now.maximum .debtor,r.now.maximum .surety,r.now.free)
def q (es : List Entry) (s : Side) (x : Sum3) := query a cut es s x

theorem witness : Facts a ∧ Allowed a cut [] (opening a) :=
  ⟨(ready_iff ..).mp rfl,(evaluate_iff ..).mp rfl⟩

def beforeD : Named := ⟨.damages,⟨205,83,⟨5,2⟩,.ask .debtor ⟨10,12,31,5,99⟩ ⟨70,29⟩⟩⟩
def beforeP : Named := ⟨.interest,⟨206,83,⟨6,2⟩,.ask .surety ⟨10,13,47,5,1⟩ ⟨0,1⟩⟩⟩

theorem third1118 :
    Articles.accept c3 80 [b3] [50,1,0,29,0] = true ∧
    Articles.accept c3 80 [b3] [50,1,0,30,0] = false ∧
    Articles.fields c3 [b3] = [70,1,0,29,0] ∧
    oldTotal a = some 99 ∧
    PrincipalCap.evaluate a.old pool cut [beforeD,beforeP] = none ∧
    stats a [line 5 (.ask .debtor ⟨10,12,31,5,99⟩ ⟨70,0,29⟩),
             line 6 (.ask .surety (wp rate) rate)] = some (full,100,80,80) := by
  repeat' first | apply And.intro | rfl



def changed := {a with bill := {b3 with gross := {b3.gross with interest := 2}}}
theorem changedFact :
    oldTotal changed = oldTotal a ∧
    Articles.fields c3 [changed.bill] = [70,2,0,29,0] ∧
    Articles.accept c3 80 [b3] [49,2,0,29,0] = false ∧
    Articles.accept c3 80 [changed.bill] [49,2,0,29,0] = true ∧
    stats changed [] = some (⟨70,2,29⟩,101,80,80) ∧
    q [] .surety ⟨49,2,29⟩ = some false ∧
    query changed cut [] .surety ⟨49,2,29⟩ = some true ∧
    query changed cut [] .surety over = some false := by
  repeat' first | apply And.intro | rfl

theorem ranges (x y z : Nat) :
    q [] .surety ⟨x,y,z⟩ = some true ↔
      0 < x+y+z ∧ x ≤ 70 ∧ y ≤ 1 ∧ z ≤ 29 ∧ x+y+z ≤ 80 := by
  have ok : evaluate a cut [] = some (opening a) := rfl
  unfold q query calculate
  rw [ok]
  change some ((opening a).ask .surety ⟨x,y,z⟩) = some true ↔ _
  rw [Option.some.injEq,Window.ask_iff]
  change (0 < x+y+z ∧ (x ≤ 70 ∧ y ≤ 1 ∧ z ≤ 29) ∧
    (Side.surety = .surety → (x ≤ 70 ∧ y ≤ 1 ∧ z ≤ 29) ∧ x+y+z ≤ 80)) ↔ _
  simp only [eq_self,forall_const,and_assoc]
  omega

theorem limits1118 :
    q [] .debtor full = some true ∧ q [] .surety full = some false ∧
    q [] .surety atCap = some true ∧ q [] .surety over = some false ∧
    q [] .surety ⟨49,1,30⟩ = some false ∧ q [] .surety ⟨51,1,29⟩ = some false ∧
    q [] .debtor ⟨51,1,29⟩ = some true ∧ q [] .debtor ⟨50,1,30⟩ = some false ∧
    q [] .surety ⟨70,0,10⟩ = some true ∧ q [] .surety ⟨60,1,19⟩ = some true ∧
    q [] .surety ⟨49,1,29⟩ = some true ∧
    Articles.accept c3 80 [b3] [49,1,0,29,0] = false ∧
    q [] .surety Sum3.zero = some false := by
  repeat' first | apply And.intro | rfl

def loan : Bond := ⟨31,83,11,.agreement,12,10,.doAct,.money 5,100⟩
def bail : Bond := ⟨47,83,47,.accessory,13,10,.doAct,.money 5,80⟩
def paid80 := fromP 6 atCap
def joint := together full atCap
def parted := together twenty atCap
def history := [parted,fromD 6 twenty,fromP 7 atCap]

theorem nominal1121 :
    (title a.old.columns .debtor).units = 70 ∧
    (title a.old.columns .surety).units = 99 ∧
    titles a = some (loan,bail) ∧
    (bond a .debtor).matches ⟨10,12,.doAct,.money 5,100⟩ = true ∧
    (bond a .surety).matches ⟨10,13,.doAct,.money 5,80⟩ = true ∧
    (bond a .surety).matches ⟨10,13,.doAct,.money 5,100⟩ = false ∧
    calculate a cut [paid80] = some ⟨loan,bail,Sum3.zero,atCap,⟨twenty,twenty,0⟩⟩ ∧
    q [paid80] .debtor twenty = some true ∧ q [paid80] .surety penny = some false ∧
    query a ⟨10,0⟩ [] .surety penny = none := by
  repeat' first | apply And.intro | rfl

theorem route1118 :
    stats a [joint] = some (full,100,80,80) ∧
    stats a [line 5 (.ask .debtor (wd full) full),line 6 (.ask .surety (wp atCap) atCap)] =
      some (full,100,80,80) ∧
    stats a [line 5 (.ask .surety (wp atCap) atCap),line 6 (.ask .debtor (wd full) full)] =
      some (full,100,80,80) ∧
    (opening a).joint full atCap = true ∧ (opening a).collect full atCap = false ∧
    (opening a).collect twenty atCap = true ∧
    stats a [joint,fromD 6 full,fromP 7 atCap] = none ∧
    stats a [joint,paid80,fromD 7 full] = none ∧
    stats a [parted,paid80,fromD 7 twenty] = some (Sum3.zero,0,0,0) ∧
    stats a history = some (Sum3.zero,0,0,0) ∧
    q history .debtor penny = some false ∧ q history .surety penny = some false := by
  repeat' first | apply And.intro | rfl

theorem partial1121 :
    (calculate a ⟨6,1⟩ history).map (fun r => r.now) = some (opening a) ∧
    calculate a ⟨6,2⟩ history = some ⟨loan,bail,twenty,Sum3.zero,⟨atCap,atCap,80⟩⟩ ∧
    query a ⟨6,2⟩ history .surety atCap = some true ∧
    calculate a cut history = some ⟨loan,bail,twenty,atCap,⟨Sum3.zero,Sum3.zero,0⟩⟩ ∧
    stats a [fromP 6 twenty] = some (atCap,80,60,60) ∧
    q [fromP 6 twenty] .surety atCap = some false ∧
    q [fromP 6 twenty] .surety ⟨30,1,29⟩ = some true ∧
    stats a [fromD 6 ⟨21,0,0⟩] = some (⟨49,1,29⟩,79,79,80) ∧
    stats a [fromP 6 rate] = some (⟨70,0,29⟩,99,79,79) ∧
    stats a [fromD 6 rate] = some (⟨70,0,29⟩,99,80,80) := by
  repeat' first | apply And.intro | rfl



theorem attacks :
    (opening a).joint rate rate = true ∧ (opening a).collect rate rate = false ∧
    (opening a).collect rate loss = true ∧
    stats a [together rate rate,fromD 6 rate,fromP 7 rate] = none ∧
    stats a [together rate rate,fromD 6 rate,fromP 7 loss] = some (⟨70,0,28⟩,98,79,79) ∧
    stats a [fromP 6 rate,fromD 7 rate] = none ∧
    stats a [fromP 6 rate,fromD 7 loss] = some (⟨70,0,28⟩,98,79,79) ∧
    stats a [fromP 6 ⟨49,2,29⟩] = none ∧
    stats a [fromP 6 over] = none ∧
    stats a [fromP 6 atCap 31] = none ∧ stats a [fromP 6 atCap 47 12] = none ∧
    stats a [fromP 6 atCap 47 13 12] = none ∧
    stats a [line 5 (.ask .surety {(wp rate) with account := 31} rate)] = none ∧
    stats a [line 5 (.ask .surety {(wp rate) with currency := 6} rate)] = none ∧
    stats a [line 5 (.ask .surety (wp rate) atCap)] = none ∧
    stats a [line 5 (.pay .surety 602 ⟨47,13,10,.money 5,79⟩ atCap)] = none ∧
    stats a [fromD 6 twenty,fromP 7 atCap 47 13 10 601] = none ∧
    stats a [fromD 6 twenty,{fromP 7 atCap with uid := 206}] = none ∧
    stats a [fromD 6 twenty,fromP 6 atCap] = none ∧
    stats a [fromP 4 rate] = none ∧ stats a [] = some (full,100,80,80) := by
  repeat' first | apply And.intro | rfl

def noInterest := {a with credit := {c3 with deed := {c3.deed with
    covers := fun c => c != .interest}}}
def prior20 (key : Option Key) := {a with credit := {c3 with
    journal := (PrincipalCap.Cases.previous20 key).journal}}
def oldTwo := {a with credit := PrincipalCap.Cases.credit,bill := PrincipalCap.Cases.bill}

theorem guards :
    stats noInterest [] = some (full,100,80,80) ∧
    query noInterest cut [] .debtor rate = some true ∧
    query noInterest cut [] .surety rate = some false ∧
    query noInterest cut [] .surety ⟨51,0,29⟩ = some true ∧
    stats (prior20 none) [] = stats a [fromD 6 twenty] ∧
    stats (prior20 (some 47)) [] = stats a [fromP 6 twenty] ∧
    stats (prior20 none) [fromP 6 rate 47 13 10 221] = none ∧
    stats {a with special := .unknown} [] = none ∧
    stats {a with credit := {c3 with deed := {c3.deed with route := .subsidiary}}} [] = none ∧
    stats {a with cap := 81} [] = none ∧
    stats {a with bill := {b3 with gross := {b3.gross with suitCosts := 1}}} [] = none ∧
    stats {a with bill := {b3 with gross := {b3.gross with clause := 1}}} [] = none ∧
    stats oldTwo [] = some (⟨70,0,30⟩,100,80,80) ∧
    (title oldTwo.old.columns .surety).units = 100 ∧ (bond oldTwo .surety).units = 80 := by
  repeat' first | apply And.intro | rfl


def scalar (t : Moment) :=
  (calculate a t history).map fun r =>
    (r.debtor.units,r.surety.units,Promise.demand .ordinary (frame a t r))

theorem timeline :
    query a ⟨5,2⟩ history .surety atCap = some true ∧
    query a ⟨5,2⟩ history .surety over = some false ∧
    query a ⟨6,2⟩ history .surety atCap = some true ∧
    query a ⟨6,2⟩ history .surety over = some false ∧
    scalar ⟨5,2⟩ = some (100,80,some ⟨10,13,47,31,.money 5,80⟩) ∧
    scalar ⟨6,2⟩ = some (100,80,some ⟨10,13,47,31,.money 5,80⟩) ∧
    scalar ⟨7,2⟩ = some (100,80,none) ∧
    query a ⟨7,2⟩ history .debtor penny = some false ∧
    query a ⟨7,2⟩ history .surety penny = some false := by
  repeat' first | apply And.intro | rfl


def after20 : Report := ⟨loan,bail,twenty,Sum3.zero,⟨atCap,atCap,80⟩⟩
def old20 : Named := ⟨.damages,header (fromD 6 twenty)⟩
def oldState : State := ⟨⟨⟨50,70⟩,0,0⟩,startAt 29⟩
theorem oldAfter :
    PrincipalCap.view a.old pool oldState = after20.now.project ∧
    PrincipalCap.ask a.old pool cut [old20] .surety ⟨50,29⟩ = some true ∧
    q [fromD 6 twenty] .surety atCap = some true ∧
    q [fromD 6 twenty] .surety ⟨50,0,30⟩ = some false := by
  have k : calculate a cut [fromD 6 twenty] = some after20 := rfl
  have old : PrincipalCap.evaluate a.old pool cut [old20] = some oldState := rfl
  exact ⟨oldHistory k old rfl rfl rfl,rfl,rfl,rfl⟩

end Dogma.Personal.Routes.JointPrincipal.Caption.SuretyThreeParts.Tests
