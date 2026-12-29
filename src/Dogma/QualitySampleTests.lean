import Dogma.QualitySample
set_option autoImplicit false
namespace Dogma.Quality.Sample.Tests
open Standard.Conform

def threshold (low : Bool) (k : Nat) : Question Result :=
  ⟨.supply,fun
    | .supply => .resolved ⟨10,k⟩
    | _ => .missing,
    false,fun _ r => [⟨.term,fun v =>
      if low then decide (r.measure≤v.reading) else decide (v.reading≤r.measure)⟩]⟩

def form (n : Nat) (pos := 2) : Result := ⟨truck pos true,n⟩
def file : Inquiry :=
  ⟨goods,[threshold true 8,threshold false 8],[form 7,form 8,form 9],.jointly⟩
def test (n : Nat) : Proof := ⟨9,3,⟨5,3⟩,⟨8,6,.thing 12,n⟩⟩
def check (i : Inquiry) (x : Proof) (pos := 3) (a := truck 2 true) :=
  (report i a ⟨5,pos⟩ x).map fun r =>
    (r.1,r.2.1.finished,r.2.2)

theorem traits :
    check file (test 8) 1=none ∧
    check file (test 7) 2=some (0,true,.unknown,false) ∧
    check file (test 7)=some (0,true,.no,false) ∧
    check file (test 8)=some (0,true,.yes,true) ∧
    check file (test 9)=some (0,true,.no,false) ∧
    check file {test 7 with what:={(test 7).what with delivery:=7}}=some (0,true,.unknown,false) ∧
    check file {test 7 with uid:=8}=some (0,true,.unknown,false) ∧
    check file {test 7 with deal:=5}=some (0,true,.unknown,false) ∧
    check file {test 8 with time:=⟨5,4⟩} 4 (truck 3 true)=some (0,false,.yes,false) ∧
    check file (test 8) 3 (truck 2 false)=some (50,false,.yes,false) := by
  repeat' first | apply And.intro | rfl

theorem together :
    check {file with available:=[form 7,form 9]} (test 7)=some (0,true,.unknown,false) ∧
    check {file with available:=[form 8 3]} (test 7)=some (0,true,.unknown,false) ∧
    check {file with available:=[form 8]} (test 7)=some (0,true,.no,false) ∧
    check {file with applicable:=[]} (test 8)=some (0,true,.unknown,false) ∧
    check {file with applicable:=[threshold true 8]} (test 9)=some (0,true,.yes,true) := by
  repeat' first | apply And.intro | rfl

end Dogma.Quality.Sample.Tests
