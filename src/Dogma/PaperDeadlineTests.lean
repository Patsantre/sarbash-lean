import Dogma.PaperDeadline
import Dogma.PaperListTests
set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 7400000
namespace Dogma.Personal.Papers.Listing.Delay.Tests
open Listing.Tests (b first second all a d)
open Exceptions (pd kp)
def past : Allegation := ⟨100,11,⟨3,1⟩,⟨3,0⟩,2,1,5,.yes⟩
def fixed : Pact := ⟨100,(1,2),.ownText,⟨1,2⟩,⟨3,0⟩,some 8,.yes⟩
def details := {fixed with parties:=(2,1),form:=.separate 108}
def amount (p : Option Pact) (x:=past) (es:=[Listing.Tests.a,d]) (file:=b) :=
  possible file all es x p
theorem latePaper :
    amount none=some ([],5) ∧ amount none past [Listing.Tests.a]=some ([second],5) ∧
    amount none {past with atTime:=⟨3,2⟩}=some ([],0) ∧
    amount none {past with paper:=10}=some ([],0) ∧
    amount none {past with byWhom:=0}=none ∧ amount none {past with against:=0}=none ∧
    amount none {past with related:=.no}=some ([],0) ∧
    amount none {past with related:=.unknown}=none ∧
    amount none {past with paper:=12}=none ∧ amount none {past with basis:=7}=none ∧
    amount none {past with ordinary:=⟨3,1⟩}=some ([],0) := by
  repeat' first | apply And.intro | rfl

theorem selected :
    amount (some fixed)=some ([],8) ∧ amount (some details)=some ([],8) ∧
    amount (some {fixed with limit:=⟨4,0⟩})=some ([],0) ∧
    amount (some {fixed with parties:=(0,2)})=none ∧
    amount (some {fixed with id:=101})=none ∧
    amount (some {fixed with effective:=.unknown})=none ∧
    amount (some {fixed with agreed:=⟨2,1⟩})=none ∧
    amount (some {fixed with form:=.separate 100})=none := by
  repeat' first | apply And.intro | rfl

def how (v : Exceptions.Reading) (u : Exceptions.Clause) :=
  (dossier {b with reading:=v,clauses:=[u]} .quotation all []).map Prod.snd
def keep := some (Status.remaining [first,second])

theorem sides :
    how .literal (pd .documents)=some .changed ∧ how .literal (kp .documents)=keep ∧
    how .exposition (pd .documents)=keep ∧ how .exposition (kp .documents)=some .changed ∧
    how .interPartes (pd .documents)=keep ∧ how .interPartes (kp .documents)=some .changed ∧
    how .literal {pd .documents with source:=.relations 0 2}=some .changed ∧
    how .interPartes {pd .documents with source:=.relations 0 2}=keep ∧
    how .literal {pd .documents with source:=.otherAct}=some .changed ∧
    how .exposition {pd .documents with source:=.otherAct}=keep ∧
    how .exposition {pd .documents with source:=.statute}=some .changed ∧
    how .literal {pd .documents with effective:=.conflict}=some .openFacts := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Papers.Listing.Delay.Tests
