import Dogma.FinePublicInterest
import Dogma.PurposeOfFineTests
set_option autoImplicit false
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

namespace Dogma.Forfeit.Law.File.Source.Purpose.Check

def book : List Link := [⟨304,enact9,8⟩, ⟨304,enact9,12⟩, ⟨305,{enact9 with minimum:=rate 11},8⟩]

theorem noBootstrap (j k : Nat) :
    explained (file false) {provision with number:=j}
      {why with citation:=j, interest:=k}=some (nine,k) ∧
    (verify book (file false) {provision with number:=j}
      {why with citation:=j, interest:=k}=some (nine,k) ↔
      j=304 ∧ (k=8 ∨ k=12)) := by
  have e : Due (file false) .law nine := (canClaim ..).mp scope.1
  have ne : enact9 ≠ {enact9 with minimum:=rate 11} := by decide
  rw [motive,evidence]
  simp [Supported,why,provision,show (file false).papers.law=some enact9 from rfl,e,
    book,ne, and_or_left]

theorem recheck :
    verify [] (file false) provision why=none ∧
    verify book (file true) provision why=some (nine,8) ∧
    verify book (file false) provision {why with interest:=12}=some (nine,12) ∧
    verify book (file false) {provision with number:=305} {why with citation:=305}=none ∧
    verify book (file false) provision {why with publicAim:=.unknown}=none ∧
    issue (file false) .law=some nine ∧
    verify book (without (file true)) provision why=none ∧
    issue (without (file true)) .agreement=some seven := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Law.File.Source.Purpose.Check
