import Dogma.AccidentalRecovery
import Dogma.GainMovementTests
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 7000000

namespace Dogma.Gain.Accident.Tests
open One.GainReturn.Movement.Tests (wire held repayments)
open One.GainReturn.Movement

def point (n : Nat) : Moment := ⟨5,n⟩
def box (k : Material) : Stock := ⟨10,20,7,k,81⟩
def record (k : Material) (x : Nat := 6) (y : Nat := 7) : Mix :=
  ⟨⟨41,7,point 0,⟨box k,⟨9,4⟩⟩⟩,⟨42,7,point 1,⟨box k,origin k⟩⟩,
   ⟨43,7,point 2,⟨box k,⟨x,y⟩⟩⟩,42,.yes⟩

def dossier (m : Mix) (who : Person := 10) (other : Person := 20) : File :=
  ⟨.mixed m,point 3,⟨43,7,point 2,42,none,who,other,.thing 81⟩,⟨point 2,.yes,[]⟩,.yes,[]⟩

def entitlement (who toWhom n : Nat) : Bond :=
  ⟨43,7,43,.enrichment,who,toWhom,.doAct,.thing 81,n⟩

theorem animalsAndTimber (k : Material) :
    title (dossier (record k))=some (entitlement 20 10 3) ∧
    title (dossier (record k 12 1) 20 10)=some (entitlement 10 20 3) ∧
    title (dossier (record k 6 8))=none ∧
    title (dossier (record k 9 4))=none ∧
    title (dossier (record k 12 1))=some (entitlement 10 20 3) ∧
    title (dossier {(record k) with attributed:=.unknown})=none ∧
    title (dossier {(record k) with fromEvent:=41})=none := by
  cases k <;> repeat' first | apply And.intro | rfl

def logs := record .timber
def animals := record .animals

theorem realCause :
    title (dossier {logs with contact:=animals.contact})=none ∧
    title (dossier {logs with contact:={logs.contact with what:=⟨box .timber,.wandering⟩}})=none ∧
    title (dossier {logs with start:={logs.start with
      what:=⟨{box .timber with place:=8},⟨9,4⟩⟩}})=none ∧
    title (dossier {logs with finish:={logs.finish with time:=point 1}})=none ∧
    title {dossier logs with cut:=point 1}=none ∧
    title {dossier logs with cut:=point 2}=some (entitlement 20 10 3) := by
  repeat' first | apply And.intro | rfl

def mistaken : Bank := ⟨⟨3,7,point 0,⟨4,55,10,20,17,1⟩⟩,wire⟩
def money : File :=
  ⟨.paidBy mistaken,point 1,⟨4,7,point 1,3,some 55,10,20,.money 1⟩,⟨point 1,.yes,[]⟩,.yes,[]⟩
def corrected := {money with debts:={money.debts with rights:=[held]}}
def supposed := returned wire 17

theorem payment :
    title money = some supposed ∧ title corrected=none ∧
    (review money).map Analysis.change = (review corrected).map Analysis.change ∧
    (review corrected).map Analysis.missing=some [.claims] ∧
    title {money with debts:={money.debts with rights:=[{held with creditor:=21}]}}=some supposed ∧
    title {money with episode:=.paidBy {mistaken with
      proposal:={mistaken.proposal with time:=point 1}}}=none ∧
    title {money with episode:=.paidBy {mistaken with
      posting:={wire with credit:={wire.credit with now:=21}}}}=none ∧
    investigate mistaken.posting money.debts repayments=
      .reply (.examined supposed ⟨5,12,0⟩ true) := by
  repeat' first | apply And.intro | rfl

def transferRef := citation (paid mistaken)
def candidate (d : Data) : Alternative := ⟨transferRef,d⟩
def agreement : Data := .instrument
  (.meetingOf Origin.both [⟨1,none,.create held⟩] none (.create held))
def wrongContract : Data := .instrument
  (.meetingOf Origin.both [⟨1,none,.create Origin.b⟩] none (.create Origin.b))
def letter (yes : Bool) : Data := .instrument
  (.declaration (if yes then [⟨.statute,⟨10,some held,.replacePrice 7⟩⟩] else [])
    ⟨10,some held,.replacePrice 7⟩ none false)
def harm (e : Evidence) : Data := .loss ⟨20,.yes,.yes,e⟩
def view (d : Data) := review {money with checks:=[candidate d]}
def showResult (d : Data) :=
  (view d).map fun y => (y.findings.map Prod.snd,y.demand)

theorem linkedReasons :
    showResult agreement=some ([.agreement],none) ∧
    showResult wrongContract=some ([.inconsistent],none) ∧
    showResult (letter true)=some ([.declaration],none) ∧
    showResult (letter false)=some ([.uncertain],none) ∧
    showResult (harm .yes)=some ([.delict],none) ∧
    showResult (harm .unknown)=some ([.uncertain],none) ∧
    showResult (harm .conflict)=some ([.inconsistent],none) ∧
    showResult (harm .no)=some ([.excluded],some supposed) ∧
    showResult (.otherLaw .yes)=some ([.anotherGround],none) ∧
    showResult (.otherLaw .no)=some ([.excluded],some supposed) := by
  repeat' first | apply And.intro | rfl

def against (q : Accident.Reference) := {money with checks:=[⟨q,agreement⟩]}
def openBook (e : Evidence) := {money with complete:=e}

theorem boundaries :
    title (against {transferRef with event:=44})=some supposed ∧
    title (against {transferRef with deal:=8})=none ∧
    title (against {transferRef with source:=12})=none ∧
    title (against {transferRef with date:=point 0})=none ∧
    title (against {transferRef with receiver:=21})=none ∧
    title (openBook .unknown)=none ∧ title (openBook .conflict)=none ∧
    (review (openBook .unknown)).map Analysis.missing=some [.rivalList .unknown] ∧
    (review (openBook .conflict)).map Analysis.missing=some [.rivalList .conflict] ∧
    title {money with checks:=[candidate (harm .no),candidate (letter true)]}=none := by
  repeat' first | apply And.intro | rfl

theorem afterReturn :
    resume money repayments=some (.reply (.examined supposed ⟨5,12,0⟩ true)) ∧
    resume corrected repayments=none ∧
    resume (openBook .unknown) repayments=none ∧
    resume {money with checks:=[candidate (harm .yes)]} repayments=none ∧
    resume (dossier animals) repayments=none := by
  repeat' first | apply And.intro | rfl

theorem notFromTwoStatements :
    ¬ ∃ predict : Pair → Option Bond, ∀ (f : File) (u : Bank), f.episode=.paidBy u →
       predict u.posting=title f := by
  rintro ⟨p,h⟩
  have yes := (h money mistaken rfl).trans payment.1
  have no := (h corrected mistaken rfl).trans payment.2.1
  rw [yes] at no
  contradiction

end Dogma.Gain.Accident.Tests
