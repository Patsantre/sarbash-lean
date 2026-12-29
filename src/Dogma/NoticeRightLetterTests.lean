import Dogma.NoticeRightLetter
import Dogma.NoticeRightTests
set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 13500000
namespace Dogma.Repeat.NoticeService.InRight.Written.Examples
open NoticeService.Tests (quote author t closed)
open Trial (exampleCase f subject installment early posted mixed witness)

def other := {subject with b:={subject.b with source:=97}}
def one := {exampleCase with sale:={f with initial:=other}}
def two := {one with link:={witness with original:=other}}
def changed (k : Nat) := {exampleCase with sale:={f with payments:=[installment k]}}
def docs (a : Option Attachment) (n : Option Nat) : Packet :=
  ⟨t 16,closed,closed,[⟨early,a,n⟩,⟨posted,a,n⟩]⟩
def marked := docs (some witness) (some 60)
def blank := docs none none
def result (i : Case) (w : Detail) (p : Packet) (v := quote) :=
  (inspect v w i p).map fun r =>
    (r.holder,r.amount,r.duty,r.mail.map fun m => (m.mail.map Prod.fst,m.sent,m.delivered))
def ok := result exampleCase .amount marked
def unverified (n : Nat) := [(20,n,some Trial.duty,(none : Option (List NoticeThing.Letter × Immediate.Finding × Immediate.Finding)))]

theorem recheck :
    subject.b.source=96 ∧ other.b.source=97 ∧ box marked = mixed ∧
    ok = [(20,60,some Trial.duty,some ([posted],.performed,.performed))] ∧
    result one .act blank = [] ∧ result two .act blank = ok ∧
    result two .source blank = unverified 60 ∧ result two .amount blank = unverified 60 ∧
    result two .act marked = unverified 60 ∧ result two .source marked = unverified 60 ∧
    result two .amount marked = unverified 60 ∧
    result two .amount (docs (some two.link) (some 60)) = ok ∧
    result two .amount (docs (some two.link) (some 60)) author = ok := by
  repeat' first | apply And.intro | rfl

theorem sum :
    result (changed 99) .source (docs (some witness) none) =
      [(20,1,some Trial.duty,some ([posted],.performed,.performed))] ∧
    result (changed 99) .amount (docs (some witness) none) = unverified 1 ∧
    result (changed 99) .amount marked = unverified 1 ∧
    result (changed 99) .source marked = unverified 1 ∧
    result (changed 99) .amount (docs (some witness) (some 1)) =
      [(20,1,some Trial.duty,some ([posted],.performed,.performed))] ∧
    result (changed 100) .act blank = [] ∧ result (changed 100) .amount marked = [] := by
  repeat' first | apply And.intro | rfl

theorem earlier :
    result exampleCase .amount {marked with docs:=[⟨early,some witness,some 60⟩]} =
      [(20,60,some Trial.duty,some ([],.missed,.missed))] ∧
    result exampleCase .amount {marked with docs:=[⟨posted,some witness,some 60⟩,
      ⟨posted,some witness,some 60⟩]} = unverified 60 := by
  repeat' first | apply And.intro | rfl

end Dogma.Repeat.NoticeService.InRight.Written.Examples
