import Dogma.EndConsequences
import Dogma.AgreementAfterTests



set_option autoImplicit false
namespace Dogma.EndConsequences.Tests
open EndScope EndScope.Advance.Tests

def pay (uid pos amount : Nat) : Payment :=
  {advance with uid := uid, time := ⟨12,pos⟩, what := {advance.what with units := amount}}

def a := pay 10 1 30
def b := pay 11 3 20
def other : Payment := {pay 12 2 100 with what := {advance.what with recipient := 77,units := 100}}
def during := pay 13 4 50
def later := pay 14 5 50

def sample (w : Option Bool) : File :=
  {single (original w) delivery advance ⟨12,6⟩ with
    pact := {(original w).pact with effective := ⟨12,4⟩}
    history := [a,other,b,during,later]}

def finished : Inquiry :=
  ⟨[],channels,true,some false,some false⟩

def unclear := {finished with checked := [.direct,.inferred]}
def yes : Rule := ⟨.direct,71,true⟩
def also : Rule := ⟨.nature,82,true⟩
def no : Rule := ⟨.inferred,96,false⟩
def both := {finished with rules := [yes,also]}
def clash := {both with rules := [yes,no,also]}

def run (w : Option Bool) (i : Inquiry) := evaluate (sample w) i
def view (w : Option Bool) (i : Inquiry) := (run w i).map Result.alternatives

theorem boundary :
    run none unclear = some ⟨1,[a,b],50,inspect unclear none⟩ ∧
    run none finished = some ⟨1,[a,b],50,inspect finished none⟩ ∧
    view none unclear = some [⟨false,[],[.coverage .nature]⟩,
                              ⟨true,[],[.coverage .nature]⟩] ∧
    view none finished = some [⟨false,[],[]⟩,⟨true,[],[]⟩] ∧
    noLaw (absences unclear) = true ∧ noPreset (absences unclear) = false ∧
    noPreset (absences finished) = true ∧
    noLaw (absences {finished with rules := [also]}) = true ∧
    noPreset (absences {finished with rules := [also]}) = false ∧
    view none {finished with rules := [also]} = some [⟨true,[.rule .nature 82],[]⟩] ∧
    view none {finished with rules := [no]} = some [⟨false,[.rule .inferred 96],[]⟩] ∧
    view none {unclear with rules := [yes]} =
      some [⟨true,[.rule .direct 71],[.coverage .nature]⟩] ∧
    view none both = some [⟨true,[.rule .direct 71,.rule .nature 82],[]⟩] ∧
    (run none both).map Result.paid = some 50 ∧
    total (without a.uid (entries (sample none))) = 20 ∧
    total (without b.uid (entries (sample none))) = 30 := by
  repeat' first | apply And.intro | rfl

theorem conflicts :
    view none clash = some [] ∧
    run none clash = some ⟨1,[a,b],50,
      ⟨[.rule .direct 71,.rule .nature 82],[.rule .inferred 96],[],[],none,
        .silent,some false,some false⟩⟩ ∧
    view none {clash with rules := [also,no,yes]} = some [] ∧
    view none {finished with rules := [yes,⟨.direct,81,false⟩]} = some [] ∧
    (run none {unclear with rules := [yes,no]}).map (fun z => z.report.ask) =
      some [.coverage .nature] ∧
    view none {unclear with rules := [yes,no]} = some [] := by
  repeat' first | apply And.intro | rfl


theorem agreement :
    view none {finished with textComplete := false} =
      some [⟨false,[],[.wording]⟩,⟨true,[],[.wording]⟩] ∧
    view (some true) finished = some [⟨true,[.agreement],[]⟩] ∧
    view (some false) finished = some [⟨false,[.agreement],[]⟩] ∧
    view (some true) both =
      some [⟨true,[.rule .direct 71,.rule .nature 82,.agreement],[]⟩] ∧
    view (some true) {finished with rules := [no]} = some [] ∧
    view (some true) {finished with rules := [no], lawBar := some true} =
      some [⟨false,[.rule .inferred 96],[]⟩] ∧
    view (some true) {finished with rules := [no], lawBar := none} =
      some [⟨false,[.rule .inferred 96],[.lawBar]⟩] ∧
    view (some true) {finished with natureBar := none} =
      some [⟨false,[],[.natureBar]⟩,⟨true,[],[.natureBar]⟩] ∧
    view (some true) {finished with natureBar := some true,lawBar := none} =
      some [⟨false,[],[]⟩,⟨true,[],[]⟩] ∧
    (run (some true) {finished with natureBar := some true}).map (fun z =>
      (z.remaining,z.report.wording,z.report.term)) = some (1,some true,.blocked) ∧
    evaluate {sample (some true) with
      part := {delivery with restrictions := ⟨false,true⟩}} finished = none ∧
    problems {sample none with cut := ⟨12,3⟩} = [.ending] ∧
    problems {sample none with cut := ⟨12,4⟩} = [] ∧
    problems {sample none with pact := {(sample none).pact with byQ := false}} = [.ending] ∧
    problems {sample none with pact := {(sample none).pact with
      subjects := [line delivery (some true),line delivery (some false)]}} = [.ending] := by
  repeat' first | apply And.intro | rfl

def history (es : List Payment) := {sample none with history := es}

theorem payments :
    entries (sample none) = [a,b] ∧
    entries (history [a,{b with time := ⟨12,4⟩}]) = [a] ∧
    entries (history [a,{b with deal := 77}]) = [a] ∧
    entries (history [a,{b with what := {b.what with forKey := 12}}]) = [a] ∧
    entries (history [a,{b with what := {b.what with object := .money 99}}]) = [a] ∧
    evaluate (history [a]) finished = some ⟨1,[a],30,inspect finished none⟩ ∧
    problems (history []) = [.receipt] ∧
    problems (history [during,later]) = [.receipt] ∧
    problems (history [b,a]) = [.trace] ∧
    problems (history [a,{b with time := a.time}]) = [.trace] ∧
    problems (history [a,{b with uid := a.uid}]) = [.trace] ∧
    problems (history [a,{a with time := b.time}]) = [.trace] ∧
    evaluate (history [a,{a with time := b.time}]) finished = none ∧
    problems (history [a,other,{b with uid := other.uid}]) = [.trace] ∧
    problems (history [a,{b with uid := a.uid,time := ⟨12,5⟩}]) = [.trace] ∧
    problems (history [pay 19 0 10,a,b]) = [] ∧
    problems (history [pay 19 0 11,a,b]) = [.excess] ∧
    problems {sample none with segment := ⟨1,3⟩} = [.link] ∧
    problems {sample none with price := {debt with source := b.uid}} = [.link] := by
  repeat' first | apply And.intro | rfl


def old (w : Option Bool) (c : After) :=
  replay (original w) delivery advance time (fromAfter c channels true)

theorem original_case (w c) :
    old w c = outcome (original w) c :=
  replay_eq _ _ _ _ _ c (fromAfter_matches ..)

theorem full_day :
    let f := history [pay 19 0 10,a,other,b,during,later]
    evaluate f finished = some ⟨1,[pay 19 0 10,a,b],60,inspect finished none⟩ ∧
    (evaluate f finished).map project = outcome (original none) {} ∧
    (evaluate f (fromAfter {implied := some true} channels true)).map project =
      outcome (original none) {implied := some true} := by
  exact ⟨rfl,rfl,rfl⟩

theorem original_numbers :
    old (some true) {} = some (1,.yes) ∧
    old none {} = some (1,.unknown) ∧
    old none {terms := some true} = some (1,.unknown) ∧
    old none {implied := some true} = some (1,.yes) ∧
    old (some true) {statute := some false} = some (1,.conflict) ∧
    old (some true) {statute := some false,restrictions := ⟨true,false⟩} = some (1,.no) ∧
    old (some true) {restrictions := ⟨false,true⟩} = some (1,.unknown) ∧
    evaluate (single given delivery advance time) finished =
      some ⟨1,[advance],60,inspect finished (some true)⟩ ∧
    replay {given with paid := {advance with uid := 8}} delivery advance time finished = none := by
  repeat' first | apply And.intro | rfl



theorem lost_information :
    ¬∃ decode : Option (Nat × Evidence) → Bool, ∀ ks,
      decode (replay (original none) delivery advance time (fromAfter {} ks true)) =
        noPreset (absences (fromAfter {} ks true)) := by
  rintro ⟨decode,h⟩
  have a : decode (some (1,.unknown)) = true := h channels
  have b : decode (some (1,.unknown)) = false := h [.direct,.inferred]
  exact Bool.noConfusion (a.symm.trans b)


theorem not_representable :
    ¬∃ c, Matches {finished with rules := [yes,⟨.direct,81,false⟩]} c := by
  rintro ⟨c,g⟩
  have p := (g.1 .direct true).mp ⟨71,.head _⟩
  have n := (g.1 .direct false).mp ⟨81,.tail _ (.head _)⟩
  cases p.symm.trans n



def pending := {finished with rules := [no], lawBar := none}
def tested (b : Bool) := {pending with lawBar := some b}

theorem unstable :
    (∀ b, Completion pending (some true) (tested b) (some true)) ∧
    view (some true) pending = some [⟨false,[.rule .inferred 96],[.lawBar]⟩] ∧
    view (some true) (tested true) = some [⟨false,[.rule .inferred 96],[]⟩] ∧
    view (some true) (tested false) = some [] := by
  constructor
  · intro b
    exact ⟨fun _ h => h,fun _ h _ => h,fun _ => rfl,(fun _ h => nomatch h),
      fun _ h => h,member,rfl,(fun h => nomatch h),(fun h => nomatch h)⟩
  · exact ⟨rfl,rfl,rfl⟩




theorem identity_limit :
    evaluate (history [a,{a with time := b.time}]) finished = none ∧
    (evaluate (history [a,{a with uid := 11,time := b.time}]) finished).map Result.paid =
      some 60 := by exact ⟨rfl,rfl⟩

end Dogma.EndConsequences.Tests
