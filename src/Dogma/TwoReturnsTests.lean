import Dogma.TwoReturnsReview
import Dogma.SeparateTests
set_option autoImplicit false
set_option maxHeartbeats 19000000
set_option maxRecDepth 12000
namespace Dogma.Repeat.ReturnBeforeExpense.TwoReturns
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense title)
open Inbox.Bases

namespace Tests
open Inbox.Bases.SecondLook.Trials (build pay debit demand back packet askQ)
def premature := Inbox.Bases.SecondLook.Trials.back 31 20 52 35
def note : Note := ⟨premature,.document 1030⟩
def test (n := 6) (paid := 0) (rs := [premature]) (mode := FilingReview.Reading.filing1239)
    (source := 10) : Dossier :=
  let i := build ([pay 10 2 1 115,pay 20 4 1 100] ++ if n=0 then [] else [pay 28 1 2 n])
    (if n=0 then [] else [debit 28 source .refund]) [demand 100] rs
  let book := if paid=0 then ReimbursementCost.Book.mk [] [] [] [] else
    ReimbursementCost.Book.mk [⟨302,⟨1,3⟩,2,2,paid⟩] [] []
      [⟨1,⟨52,52,17,2,4,2,paid,20,.repeatRegress⟩,302,none⟩]
  ⟨i,book,packet [],askQ mode⟩
def preview (d : Dossier) (ns := [note]) (m := Interpretation.reserved) :=
  (inspect d ns m).answers.map fun p => (p.priorPaid,p.priorLeft,p.entries)
def after := Inbox.Bases.SecondLook.Trials.back 31 20 52 55
def atReceipt := test 6 100 [after] .receipt1238
def filed := test 6
def completed := test 6 100
def worker (base := atReceipt) :=
  let p : ReimbursementCost.Payment := ⟨1,⟨52,52,17,3,4,2,100,20,.repeatRegress⟩,302,some 502⟩
  let paper : ReimbursementCost.Paper := ⟨502,⟨1,36⟩,2,.instruction,1,p.wire,302⟩
  let book := ReimbursementCost.Book.mk [⟨302,⟨1,3⟩,2,3,100⟩] [paper] [] [p]
  {base with book:=book}
def loose := {premature with settledBy:=999}
def ref999 := test 6 100 [loose]
def changed (n : Nat) := {premature with amount:=n}
def tryAmount (n : Nat) :=
  preview (test 6 0 [changed n]) [⟨changed n,note.link⟩]

def connected : Account := ⟨20,0,100,100,31,0,.due 2 1 100 69,
    some ⟨2,1,some ⟨100,69,0⟩⟩⟩
def offered : Account := ⟨20,100,0,0,31,31,.due 2 1 100 69,
    some ⟨2,1,some ⟨100,69,100⟩⟩⟩

theorem repeated3521 :
    (inspect filed [note]).previous.accounts=[] ∧
    (inspect filed [note]).previous.strictResult=.error (.history (.payment ⟨35,20,.noReceipt⟩)) ∧
    (inspect filed [note]).events.map Life.Event.id=[1,2,10,20,28,35] ∧
    (inspect filed [note]).originals=[debit 28 10 .refund] ∧
    preview filed=[(6,9,[offered])] ∧ preview (test 0)=[(0,15,[offered])] ∧
    preview completed=[(6,9,[connected])] ∧ preview atReceipt []=[(6,9,[connected])] ∧
    preview (test 6 0 [premature] .receipt1238)=[] ∧
    preview (test 6 100 [premature] .receipt1238)=[] := by
  repeat' first | apply And.intro | rfl

theorem agent :
    (inspect (worker atReceipt) []).previous.strictResult.toOption.isSome=false ∧
    (inspect (worker atReceipt) []).events.map Life.Event.id=[1,2,10,20,28,52,55] ∧
    (inspect (worker atReceipt) []).events.filter (·.id==52)=[pay 52 3 4 100] ∧
    preview (worker atReceipt) [] .settled=[(6,9,[connected])] ∧
    preview (worker (test 6 100 [] .receipt1238)) []=[(6,9,[
      ⟨20,0,100,100,0,0,.due 2 1 100 100,some ⟨2,1,some ⟨100,100,0⟩⟩⟩])] := by
  repeat' first | apply And.intro | rfl

theorem boundaries :
    preview (test 15)=[(15,0,[offered])] ∧ preview (test 16)=[] ∧
    (tryAmount 100).length=1 ∧ tryAmount 101=[] ∧
    preview (test 6 0 [premature] .filing1239 20)=[] ∧
    preview (test 6 0 [premature,premature])=[] ∧ preview filed []=[] ∧
    preview filed [⟨premature,.document 1031⟩]=[] := by
  repeat' first | apply And.intro | rfl

theorem references3518 :
    (inspect filed [note]).links=[(35,.open)] ∧
    (inspect completed [note]).links=[(35,.matched)] ∧
    (inspect ref999 [⟨loose,note.link⟩]).links=[(35,.pointsElsewhere)] ∧
    preview ref999 [⟨loose,note.link⟩]=[(6,9,[connected])] ∧
    preview ref999 [⟨loose,note.link⟩] .settled=[] ∧
    preview filed [note] .settled=[] ∧ preview completed [note] .settled=[(6,9,[connected])] := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Repeat.ReturnBeforeExpense.TwoReturns
