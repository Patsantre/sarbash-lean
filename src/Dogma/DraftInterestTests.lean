import Dogma.DraftInterest
set_option autoImplicit false
namespace Dogma.Faith.Negotiations.Interest.Tests
open Trial TextTrials

def agreed : Agreement := ⟨entry 3 .contract,8,1,2⟩
def laterUse : Use := ⟨press,3,.yes⟩
def page : File := ⟨examplePart,⟨4,6⟩,text8,proposal,words,some agreed,some laterUse⟩
def early := {page with cut:=⟨4,2⟩}
def innocent := {page with clause:={words with intention:=.no}}
def whenUsed (u : Use) := alternatives {page with reading:=some u} true

theorem advantageCases :
    alternatives page true=some [used] ∧
    whenUsed {laterUse with ownAdvantage:=.no}=some [quiet] ∧
    whenUsed {laterUse with ownAdvantage:=.unknown}=some [quiet,used] ∧
    whenUsed {laterUse with ownAdvantage:=.conflict}=some [] ∧
    whenUsed {laterUse with closeId:=4}=some [quiet] ∧
    whenUsed {laterUse with act:={press with uid:=1}}=some [quiet] ∧
    whenUsed {laterUse with act:={press with time:=⟨4,3⟩}}=some [quiet] ∧
    whenUsed {laterUse with act:={press with what:={press.what with version:=9}}}=some [quiet] ∧
    whenUsed {laterUse with act:={press with what:={press.what with other:=21}}}=some [quiet] ∧
    alternatives {page with accepted:=some {agreed with signedId:=3}} true=some [attemptOnly] ∧
    alternatives {page with accepted:=some {agreed with text:=9}} true=some [attemptOnly] := by
  repeat' first | apply And.intro | rfl

theorem beforeAfter :
    alternatives {page with cut:=⟨4,1⟩} true=some [attemptOnly] ∧
    alternatives early true=some [attemptOnly] ∧
    alternatives {page with cut:=⟨4,3⟩} true=some [quiet] ∧
    alternatives {page with accepted:=none} true=some [attemptOnly] ∧
    check [proposal,signed 8] [press]=some [used] ∧
    alternatives {page with log:=[proposal,signed 8]} true=some [attemptOnly] ∧
    alternatives {page with log:=text8++[entry 12 .contract,entry 12 .contract]} true=some [used] ∧
    alternatives {page with cut:=⟨4,5⟩} true=some [used] := by
  repeat' first | apply And.intro | rfl

theorem meanings :
    alternatives innocent true=some [⟨false,true,false,false⟩] ∧
    alternatives innocent false=some [⟨false,true,false,true⟩] ∧
    casesOfUse innocent true=some [false] ∧ casesOfUse innocent false=some [true] ∧
    casesOfUse page true=some [true] ∧ casesOfUse page false=some [true] ∧
    casesOfUse early false=some [false] ∧
    casesOfUse {page with clause:={words with intention:=.unknown}} true=some [false,true] ∧
    casesOfUse {page with clause:={words with ambiguous:=false}} false=some [false] := by
  repeat' first | apply And.intro | rfl

end Dogma.Faith.Negotiations.Interest.Tests
