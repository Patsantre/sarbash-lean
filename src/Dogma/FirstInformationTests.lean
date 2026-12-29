import Dogma.FirstInformationPrior
import Dogma.GuaranteeClosingNoticeTests
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
namespace Dogma.Guarantee.End.Accord.Closing.Knowledge.FirstInformation.Tests
open Trial (n d y core seen period check)
def mark (v : Evidence) := {seen with learned:=v}
def before (v : Evidence) := {n with records:=[mark v]}
def early (a := Performance.late) : Result :=
  ⟨.duty ⟨14,1⟩,some ⟨14,3⟩,some a⟩
def later : Result := ⟨.duty ⟨14,3⟩,some ⟨14,5⟩,some .onTime⟩
def find (q : Docket) (v := View.arrival) := inspect .term q v period



theorem collision :
    check (before .conflict)=some .onTime ∧ find (before .conflict)=some [] ∧
    check (before .unknown)=none ∧ find (before .unknown)=some [early,later] ∧
    find (before .yes)=some [early] ∧ find (before .no)=some [later] ∧
    find (before .unknown) .dispatch=some [early .onTime,later] ∧
    find {d with complete:=.unknown}=none ∧
    inspect .term d .arrival (fun _ => none)=some [⟨.duty ⟨14,1⟩,none,none⟩] := by
  repeat' first | apply And.intro | rfl

theorem repeated :
    find {n with records:=[seen,mark .no]}=some [] ∧
    find {n with records:=[mark .no,seen]}=some [] ∧
    find {n with records:=[seen,mark .unknown]}=some [early] ∧
    find {n with records:=[mark .unknown,mark .unknown]}=some [early,later] ∧
    find {n with records:=[{expressed y with learned:=.no}]}=some [] ∧
    find {n with records:=[{mark .conflict with guarantee:=6}]}=some [later] ∧
    find {n with records:=[{mark .conflict with byWhom:=2}]}=some [later] ∧
    find {n with records:=[{mark .conflict with atTime:=⟨14,0⟩}]}=some [later] ∧
    find {n with records:=[{mark .conflict with reason:=.expiry}]}=some [later] := by
  repeat' first | apply And.intro | rfl

theorem firstMail :
    find core=some [⟨.notShown,none,none⟩] ∧
    find {core with records:=[mark .unknown]}=some [⟨.notShown,none,none⟩,early .missed] ∧
    find {core with records:=[seen]}=some [early .missed] ∧
    find {d with letters:=[{y with recipient:=1}]}=some [early .missed] ∧
    find {d with letters:=[{y with received:=some ⟨14,2⟩}]}=none ∧
    find {d with letters:=[{y with received:=some ⟨14,3⟩}]}=some [early .onTime] ∧
    find {d with letters:=[{y with received:=some ⟨14,4⟩}]}=some [early] := by
  repeat' first | apply And.intro | rfl

theorem histories :
    (¬∃ w, Possible (pool .term (before .conflict)) w) ∧
    (∃ w, Possible (pool .term (before .unknown)) w ∧
      FirstAt .term (before .unknown) w ⟨14,1⟩) ∧
    (∃ w, Possible (pool .term (before .unknown)) w ∧
      FirstAt .term (before .unknown) w ⟨14,3⟩) := by
  refine ⟨((impossible .term (before .conflict) .arrival period).mp rfl).2,?_,?_⟩
  · exact ((duty .term (before .unknown) .arrival period ⟨14,1⟩).mp
      ⟨some ⟨14,3⟩,some .late,[early,later],rfl,.head _⟩).2.2
  · exact ((duty .term (before .unknown) .arrival period ⟨14,3⟩).mp
      ⟨some ⟨14,5⟩,some .onTime,[early,later],rfl,.tail _ (.head _)⟩).2.2

end Dogma.Guarantee.End.Accord.Closing.Knowledge.FirstInformation.Tests
