import Dogma.GuaranteePrompt
import Dogma.GuaranteePrincipalTests
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Dogma.Guarantee.Review.Principal.Rate.Trial
open Principal.Example (give batch edge lastLeaf)
def limit : Bound := fun d => if d.act=.annex 1 0 then some ⟨14,2⟩ else some edge
def notice := give .notice
def copy := give (.copy Call.amended) ⟨11,3⟩
def all := [notice,copy,give (.annex 0 0 Call.act),give (.annex 0 1 Call.explanation),lastLeaf]
def state (v : Reading) (xs := all) (l := limit) := listFor bank batch ⟨15,2⟩ xs v l
def first : Duty := ⟨.copy,⟨11,1⟩⟩
def last : Duty := ⟨.annex 1 0,⟨14,1⟩⟩
def read (v : Reading) (xs : List Transfer) (d : Duty) (l := limit) :=
  check bank batch ⟨15,2⟩ xs v l d
theorem delay :
    state .both=some (true,true,[(.notify,true,some .prompt),(.copy,true,some .late),
      (.annex 0 0,true,some .prompt),(.annex 0 1,true,some .prompt),(.annex 1 0,true,some .prompt)]) ∧
    state .noticeOnly=some (true,true,[(.notify,true,some .prompt),(.copy,true,some .noSeparateDeadline),
      (.annex 0 0,true,some .noSeparateDeadline),(.annex 0 1,true,some .noSeparateDeadline),
      (.annex 1 0,true,some .noSeparateDeadline)]) ∧
    read .both [] first=(.copy,false,some .late) ∧
    read .noticeOnly [] first=(.copy,false,some .noSeparateDeadline) ∧
    read .both [copy] first (fun _ => none)=(.copy,true,some .unclear) ∧
    read .both [{copy with time:=edge}] first=(.copy,true,some .prompt) ∧
    read .both [{copy with recipient:=1}] first=(.copy,false,some .late) := by
  repeat' first | apply And.intro | rfl

theorem addition :
    read .both [lastLeaf] last=(.annex 1 0,true,some .prompt) ∧
    read .both [lastLeaf] last (fun _ => some edge)=(.annex 1 0,true,none) ∧
    read .both [{lastLeaf with time:=⟨14,0⟩}] last=(.annex 1 0,false,some .late) ∧
    read .both [{lastLeaf with time:=⟨14,3⟩}] last=(.annex 1 0,true,some .late) ∧
    read .both [{lastLeaf with sent:=.annex 1 0 Call.act}] last=(.annex 1 0,false,some .late) := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Review.Principal.Rate.Trial
