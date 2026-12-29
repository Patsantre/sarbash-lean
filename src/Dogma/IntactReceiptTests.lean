import Dogma.IntactReceiptLaw
import Dogma.SideReceiptTests
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 8000000
namespace Dogma.Repeat.ReturnBeforeExpense.SurplusMap.Apart.Intact
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense distinct Unique)
open Inbox.Bases
open TwoReturns (main priorMarks Interpretation)
namespace Examples
open Inbox.Bases.SecondLook.Trials (pay msg demand packet)

def base (g : Option Bool) := Trials.ask (Apart.Tests.file Trials.direct g)
def presentation (g : Option Bool) (pos : Nat) (v := FilingReview.Reading.filing1239) :=
  Trials.ask (Apart.Tests.file (Trials.file 11 ⟨[],[],[],[]⟩ v [] 6 [demand 100 20 pos]) g)
def conflict (g : Option Bool) (pos : Nat) :=
  Trials.ask (Apart.Tests.file (Trials.file 11 Trials.personalBook (docs:=[demand 100 20 pos])) g)
def mail (g : Option Bool) (pos : Nat) (sent := 13) :=
  let d := (base g).file
  Trials.ask {d with packet:=packet [msg sent pos]}

def datedOnly (n : Nat) :=
  let d := (base none).file
  let b := d.prior.base
  let f := fun (j : Nat) => if j=28 then some ⟨1,n,⟨some false, some false⟩⟩ else b.awareness j
  Trials.ask {d with prior:={d.prior with base:={b with awareness:=f}}}

def brief (r : Report) := r.separateAmounts.map fun xs => xs.map fun x => (x.source,x.decision)
def guarded (i) := brief (read i).report
def oldRows (i) := brief (examine i)
def hit (i) := (read i).timing.matchesAt.map (fun a => (a.1.key,a.2.id))
def reason (i) := (read i).report.obstacle.map fun u => (u.label.payment,u.reason)

theorem paid :
    guarded (base none)=[[(20,.due 2 1 100 69)]] ∧
    guarded (base (some false))=guarded (base none) ∧
    reason (base none)=some (28,.unknown) ∧ reason (base (some false))=some (28,.excluded) ∧
    hit (base none)=[] ∧ guarded (base (some true))=[] ∧
    (read (base (some true))).report.original.strictAnswers.map Answer.entries=
      [[Apart.Tests.connected]] := by
  repeat' first | apply And.intro | rfl

theorem onDocument :
    oldRows (conflict none 28)=[[(20,.due 2 1 100 69)]] ∧
    guarded (conflict none 28)=[] ∧ guarded (conflict (some false) 28)=[] ∧
    hit (conflict none 28)=[(1028,28)] ∧ hit (conflict (some true) 28)=[(1028,28)] ∧
    reason (conflict none 28)=some (28,.unknown) ∧
    (read (conflict none 28)).report.events.map Life.Event.id=[1,2,10,11,20,28,52,55] ∧
    guarded (conflict none 27)=[[(20,.due 2 1 100 69)]] ∧
    guarded (conflict none 29)=[[(20,.due 2 1 100 69)]] := by
  repeat' first | apply And.intro | rfl

theorem noPayment :
    oldRows (presentation none 28)=[[(20,.due 2 1 100 100)]] ∧
    guarded (presentation none 28)=[] ∧ guarded (presentation (some false) 28)=[] ∧
    hit (presentation none 28)=[(1028,28)] ∧
    guarded (presentation none 28 .receipt1238)=[] ∧
    guarded (presentation none 27)=[[(20,.due 2 1 100 100)]] ∧
    guarded (presentation none 29)=[[(20,.due 2 1 100 100)]] ∧
    guarded (presentation none 27 .receipt1238)=[[(20,.pending)]] ∧
    guarded (presentation none 29 .receipt1238)=[[(20,.pending)]] := by
  repeat' first | apply And.intro | rfl

theorem onDelivery :
    hit (mail none 28)=[] ∧ (read (mail none 28)).timing.shared=false ∧
    oldRows (mail none 28)=[[(20,.due 2 1 100 69)]] ∧
    guarded (mail none 27)=[[(20,.due 2 1 100 69)]] ∧
    guarded (mail none 28)=[] ∧ guarded (mail (some false) 28)=[] ∧
    guarded (mail none 29)=[[(20,.due 2 1 100 69)]] ∧
    (read (mail none 29 28)).timing.shared=false ∧ guarded (mail none 29 28)=[] := by
  repeat' first | apply And.intro | rfl

theorem future :
    oldRows (datedOnly 91)=[[(20,.due 2 1 100 69)]] ∧
    guarded (datedOnly 90)=[[(20,.due 2 1 100 69)]] ∧
    (read (datedOnly 91)).timing.shared=false ∧
    guarded (datedOnly 91)=[] ∧ hit (datedOnly 91)=[] := by
  repeat' first | apply And.intro | rfl

end Examples
end Dogma.Repeat.ReturnBeforeExpense.SurplusMap.Apart.Intact
