import Dogma.ReturnBeforeExpenseTests
import Dogma.RegressLimit
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 45000

namespace Dogma.Repeat.ReturnBeforeExpense.Installments.Tests
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual expense)
open ReturnBeforeExpense.Tests (file ask reg paid put doc note piece net)
open PaperTotal (Pairing Relation Measure Numbering)
abbrev V := FilingReview.Reading



def A := doc 834 102 15 34
def B (n := 66) := doc 866 102 19 n
def ab (n := 66) (rel := Relation.addition 34) (m := Measure.combined) : Pairing :=
  ⟨102,A,B n,rel,m⟩
def onA : Pairing := {ab with measure := .withinOne 834}
def onB : Pairing := {ab with measure := .withinOne 866}
def r34 (t := 16) (n := 34) := reg 104 t n
def r66 (t := 21) (n := 66) := reg 105 t n
def cash (t := 21) := [r34, r66 t]
def k34 (t := 18) (key := 105) := put 116 t 34 102 key
def k66 (n := 66) := put 117 22 n
def dossier (v : V) (rs : List ReimbursementCost.Payment := []) (ps : List Cash := [])
    (b : Pairing := ab) (g : Option Bool := some true) :=
  file ps rs v [b.first,b.second] g

def paid34 := dossier .receipt1238 cash [k34]
def byR := [Note.mk k34 (.receipt 104)]
def byA := [note k34 834]
def answer (d : Dossier) (ns : List Note) (b := ab)
    (v := Numbering.actualClosing) (s := Scope.portion) :=
  (inspect d ns b s v).decisions.map (·.event.decision)
def atFiling := dossier .filing1239 cash [k34]
def pro := dossier .proportional cash [k34]
def closed (v : V) := dossier v cash [k34,k66]
def splitAt (v : V) (u : Nat) := dossier v [r34 u,r66] [k34]

def initial (d : Dossier) (ns : List Note) := inspect d ns ab .portion .actualClosing

def oldAnswers (d : Dossier) (ns : List Note) :=
  (initial d ns).prior.answers.map fun z => z.items.map (·.event.decision)

theorem retained :
    (initial paid34 byR).prior.original.strictResult =
      .error (.history (.payment ⟨116,102,.incomplete 100 34⟩)) ∧
    (initial pro byR).prior.original.strictResult =
      .error (.history (.payment ⟨116,102,.incomplete 100 34⟩)) ∧
    (initial pro byR).prior.original.events.map (·.id)=[91,92,101,102,104,116,105] ∧
    oldAnswers pro byR=[[.due 22 11 100 66]] ∧ oldAnswers paid34 byR=[] ∧
    oldAnswers atFiling byA=[] ∧ net paid34=net pro ∧
    expense paid34.book 102=100 ∧ back paid34 102=34 ∧ net paid34=(166,0,-166) := by
  repeat' first | apply And.intro | rfl

theorem timing :
    answer paid34 byR=[] ∧ answer (dossier .fullReceipt cash [k34]) byR=[] ∧
    answer atFiling byA=[.due 22 11 100 66] ∧ answer pro byR=[.due 22 11 100 66] ∧
    answer pro byA=[] ∧ answer atFiling byR=[] ∧
    answer (splitAt .filing1239 20) byA=[.due 22 11 100 66] ∧
    answer (splitAt .proportional 20) byR=[] ∧
    answer (splitAt .proportional 17) byR=[.due 22 11 100 66] ∧
    answer (splitAt .proportional 18) byR=[] ∧
    answer (dossier .filing1239 cash [k34 15]) [note (k34 15) 834]=[] := by
  repeat' first | apply And.intro | rfl

def addressed (k : Nat) := [note (k34 20) k]
def late := dossier .filing1239 cash [k34 20]
def next := put 118 24 1
def small (v : V) := dossier v cash [k34,next]
def flip := dossier .filing1239 cash [put 119 20 66,put 120 22 34]

theorem pointer :
    answer atFiling []=[] ∧ answer pro []=[] ∧
    answer atFiling [note k34 866]=[] ∧ answer pro [⟨k34,.receipt 105⟩]=[] ∧
    answer atFiling (byA++byA)=[] ∧
    answer late (addressed 834)=[.due 22 11 100 66] ∧
    answer late (addressed 866)=[.due 22 11 100 66] ∧
    answer late (addressed 835)=[] ∧
    answer flip [note (put 119 20 66) 866,note (put 120 22 34) 834]=[.due 22 11 100 0] ∧
    answer (small .filing1239) (byA++[note next 834])=[] ∧
    answer (small .filing1239) (byA++[note next 866])=[.due 22 11 100 65] ∧
    answer (small .proportional) (byR++[⟨next,.receipt 104⟩])=[] ∧
    answer (small .proportional) (byR++[⟨next,.receipt 105⟩])=[.due 22 11 100 65] := by
  repeat' first | apply And.intro | rfl

theorem boundary :
    answer (closed .filing1239) byA=[.due 22 11 100 0] ∧
    answer (closed .proportional) byR=[.due 22 11 100 0] ∧
    answer (dossier .proportional cash [k34,k66 65]) byR=[.due 22 11 100 1] ∧
    answer (dossier .proportional cash [k34,k66 67]) byR=[] ∧
    answer (dossier .proportional [r34] [k34]) byR ab .reservedKey=[.due 22 11 34 0] ∧
    answer (dossier .proportional [r34] [k34]) byR=[] ∧
    answer (dossier .filing1239 [] [k34]) byA ab .reservedKey=[.due 22 11 100 66] ∧
    answer (dossier .filing1239 cash [k34 18 999]) [note (k34 18 999) 834]=[] := by
  repeat' first | apply And.intro | rfl

def thirtyFive := put 116 18 35
def signal := dossier .firstReceipt cash [thirtyFive]
def refFirst := [Note.mk thirtyFive (.receipt 104)]

theorem limits :
    answer signal refFirst ab .actualClosing .notice=[.due 22 11 100 65] ∧
    answer signal refFirst ab .actualClosing .portion=[] ∧
    answer (dossier .proportional cash [thirtyFive]) refFirst ab .actualClosing .notice=[] ∧
    answer (dossier .proportional cash [k34] ab none) byR=[] ∧
    answer (dossier .proportional cash [k34] ab (some false)) byR=[] ∧
    answer pro byR (ab 66 .correction)=[] ∧ answer pro byR (ab 66 .duplicate)=[] ∧
    answer pro byR (ab 66 .unknown)=[] ∧ answer pro byR (ab 66 .conflict)=[] ∧
    answer pro byR (ab 66 (.addition 35))=[] ∧
    answer (dossier .proportional cash [k34] (ab 65)) byR (ab 65)=[] ∧
    answer (dossier .proportional cash [k34] (ab 67)) byR (ab 67)=[] ∧
    answer (dossier .proportional cash [{k34 with payee:=44}])
      [⟨{k34 with payee:=44},.receipt 104⟩]=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Repeat.ReturnBeforeExpense.Installments.Tests
