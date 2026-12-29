import Dogma.ImmediateInventory
import Dogma.ImmediateUnknown
import Dogma.SeriesExtensionData
import Dogma.SeriesTrials
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 14000000
namespace Dogma.Repeat.Immediate.SeriesLink.Samples
open Life Life.Ledger Mixed Revision Integrated Common Pilot Check
open Dogma.Repeat.Slice.Resolution
def decision := requestOf .delivery .both .filing1239 .paymentsOnly
def withoutProposal :=
  let i := two 0
  {i with base:={i.base with offers:=[]}}
def newWire (p : Path) : Next.Batch :=
  ⟨4,[⟨5,6,7,if p=.refund then 1 else 2,4,2,2,4,p⟩]⟩
def after (i : Integrated.Request) (p : Path) :=
  Next.extend i (newWire p)
def jointly :=
  let i := Series.Tests.onePaid
  {i with base:={i.base with awareness:=fun id => some ⟨1,0,⟨some false,some (id==5)⟩⟩}}
def rigid := {(both .unaware .both) with unit:=.together,costs:=[⟨4,.yes,false⟩,⟨5,.yes,false⟩]}
def questionMark : Packet :=
  let m := item 7 .no
  given [{m with sent:={m.sent with prompt:=.conflict}}] ⟨4,7⟩
def uncertainMail := {lateMail with delivered:={lateMail.delivered with exhaustive:=.unknown}}
def display (i : Integrated.Request) (s : Packet) (q : Question) :=
  let x := showBoth i s q
  ((x.1.toOption.map fun xs => xs.map fun a =>
    (a.id,a.cash.proposed,a.cash.payments.map (·.payment),a.cash.paid,
     a.file.documents.length,a.file.fullFiling .checkBalance 2,a.file.received,a.returned)),
     x.2.toOption.map fun y => y.2.length)
def presented (i : Integrated.Request) :=
  (inventory i 3).toOption.map fun xs => xs.map (fun a => (a.id,a.file.documents))
def admittedNext (i : Integrated.Request) (p : Path) :=
  (Integrated.evaluate (after i p) strict).toOption.isSome

def cashFor (paid back : Nat) :=
  some [(4,[Path.repeatRegress],if paid=0 then [] else [5],paid,1,true,paid,back)]
def noCash := some [(4,([] : List Path),([] : List Nat),0,0,false,0,0),
                     (7,[],[],0,0,false,0,0)]
def noPapers := given [] ⟨4,7⟩

theorem disputed :
    actualAt (two 2) (heardAt 7 .conflict) decision=some [] ∧
    display (two 2) (heardAt 7 .conflict) decision=(cashFor 2 0,some 0) ∧
    display (two 2) questionMark decision=(cashFor 2 0,some 0) ∧
    display (two 2) uncertainMail decision=(cashFor 2 0,none) ∧
    display (two 0) lateMail {decision with costs:=[⟨4,.yes,true⟩]}=(cashFor 0 0,some 0) ∧
    display (twoCosts 4) at80 (both .literal)=(noCash,some 0) ∧
    display (twoCosts 7) at80 decision=(noCash,some 0) := by
  repeat' first | apply And.intro | rfl

theorem realPayments :
    display (two 0) lateMail decision=(cashFor 0 0,some 1) ∧
    display (two 1) lateMail decision=(cashFor 1 0,some 1) ∧
    display (two 2) lateMail decision=(cashFor 2 0,some 1) ∧
    display (attempt 2 1) noPapers decision=(cashFor 2 1,some 1) ∧
    display (attempt 2 2) noPapers decision=(cashFor 2 2,some 1) ∧
    display (attempt 2 3) noPapers decision=(none,none) ∧
    simultaneous (attempt 2 1) lateMail=false ∧
    display (attempt 2 1) lateMail decision=(cashFor 2 1,none) ∧
    presented (two 0)=presented (two 1) ∧ presented (two 0)=presented (two 2) := by
  repeat' first | apply And.intro | rfl

theorem nextPaths :
    focus (two 0) lateMail decision=some [options] ∧
    focus withoutProposal lateMail decision=some [options] ∧
    presented (two 0)=presented withoutProposal ∧
    presented (two 0)=presented (after withoutProposal .refund) ∧
    admittedNext (two 0) .refund=false ∧
    admittedNext withoutProposal .refund=true ∧
    admittedNext (two 0) .repeatRegress=true ∧
    admittedNext withoutProposal .repeatRegress=true ∧
    focus (after (two 0) .refund) lateMail decision=none ∧
    focus (after (two 0) .repeatRegress) lateMail decision=usable true ∧
    focus (after withoutProposal .refund) lateMail decision=
      some [(true,[.refund],[(4,true,true,.refund)])] ∧
    focus (after withoutProposal .repeatRegress) lateMail decision=usable true ∧
    display (after withoutProposal .refund) lateMail decision=
      (some [(4,[],[5],2,1,true,0,0)],some 1) ∧
    display (after withoutProposal .repeatRegress) lateMail decision=
      (some [(4,[],[5],2,1,true,2,0)],some 1) := by
  repeat' first | apply And.intro | rfl

def brief (i : Integrated.Request) :=
  (focus i lateMail decision,presented i)



abbrev Summary := Option (List (Bool × List Path × List (EventId × Bool × Bool × Outcome))) ×
  Option (List (EventId × List FilingReview.Row))
theorem insufficient : ¬ ∃ f : Summary → Bool, ∀ i, f (brief i)=admittedNext i .refund := by
  rintro ⟨f,h⟩
  obtain ⟨a,b,c,_,d,e,_⟩ := nextPaths
  have eq : brief (two 0)=brief withoutProposal := by simp only [brief,a,b,c]
  have z := (h (two 0)).symm.trans ((congrArg f eq).trans (h withoutProposal))
  rw [d,e] at z
  contradiction

theorem emptyMenu :
    focus jointly at80 rigid=
      some [(true,[],[(4,true,true,.due 2 1 1 1),(5,true,false,.unchosen)])] ∧
    focus (twoCosts 4) at80 (both .unaware)=some [] ∧
    focus (twoCosts 7) at80 (both .unaware .both)=
      some [(true,[.refund],[(4,true,true,.unchosen),(7,true,false,.unchosen)])] := by
  repeat' first | apply And.intro | rfl
end Dogma.Repeat.Immediate.SeriesLink.Samples
