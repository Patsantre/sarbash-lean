import Dogma.EndLawLine
import Dogma.EndLawReachTests

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.EndConsequences.Reach.Specific.Tests
open EndScope Examples

def twin : Line := ⟨goods 211 311 90,right.price⟩
def same := {book with
  pact:={book.pact with subjects:=[line left.part,line twin.part]}
  register:=[left,twin]}
def paper := {same with
  pact:={same.pact with subjects:=[line left.part (some false),line twin.part]}
  law:={book.law with laws:=[]}}
def specific (t := twin) (s := first) : Appendix :=
  {laws:=[(ref t,s,⟨.direct,51,true⟩)]}
def inspect (b : Record) (a : Appendix) (t : Line) :=
  (query b a t).map Result.alternatives

theorem separates :
    ordinary same left twin = some (payment 30,payment 20) ∧
    decideBoth same {} left twin = some (payment 30,payment 20) ∧
    decideBoth paper (specific twin) left twin = some (none,payment 20) ∧
    decideBoth paper (specific twin) twin left = some (payment 20,none) ∧
    inspect paper (specific twin) left = some [⟨false,[.agreement],[]⟩] ∧
    inspect paper (specific twin) twin = some [⟨true,[.rule .direct 51],[]⟩] ∧
    (joint paper (specific twin) left twin).map (fun u => (u.1.payments,u.2.payments)) =
      some ([p],[q]) ∧
    decideBoth paper (specific twin) twin twin = none := by
  repeat' first | apply And.intro | rfl

def less := {paper with law:={paper.law with examined:=[(any,.direct),(any,.nature)]}}
def just (t : Line) := {specific twin with examined:=[(ref t,any,.inferred)]}
def differentPrice := {twin with price:={twin.price with source:=391}}
def changed := {twin with part:=goods 211 310 90}


theorem outside :
    inspect less (just left) twin = some [⟨true,[.rule .direct 51],[.coverage .inferred]⟩] ∧
    inspect less (just twin) twin = some [⟨true,[.rule .direct 51],[]⟩] ∧
    inspect less (just twin) left = some [⟨false,[.agreement],[.coverage .inferred]⟩] ∧
    inspect paper (specific differentPrice) twin = some [⟨false,[],[]⟩,⟨true,[],[]⟩] ∧
    inspect paper (specific changed) twin = some [⟨false,[],[]⟩,⟨true,[],[]⟩] ∧
    inspect paper (specific twin {first with minimum:=21}) twin = some [⟨false,[],[]⟩,⟨true,[],[]⟩] ∧
    inspect paper (specific twin {first with untilTime:=some cut}) twin = some [⟨false,[],[]⟩,⟨true,[],[]⟩] ∧
    inspect paper (specific twin {first with minimum:=20}) twin =
      some [⟨true,[.rule .direct 51],[]⟩] := by
  repeat' first | apply And.intro | rfl

end Dogma.EndConsequences.Reach.Specific.Tests
