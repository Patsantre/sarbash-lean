import Dogma.FilingPresentation
import Dogma.FilingNominalTests
set_option autoImplicit false
namespace Dogma.Optional.Filing.Nominal.Presentation
open Alternative Time Demand


def put (f : File) (b : Tender) (a : Option Step) :=
  {f with i:={f.i with h:={f.i.h with tender:=some {b with acceptance:=a}}}}

theorem sameTerms (r f b x y) :
    due r (put f b x) = due r (put f b y) := by
  cases r <;> rfl

theorem unchanged (r f b x y s) (l : Found (put f b x)) (p : Found (put f b y)) :
    (examine r (put f b x) s).duty=(examine r (put f b y) s).duty ∧
    (examine r (put f b x) s).byTerms=(examine r (put f b y) s).byTerms := by
  have hi (a) (k : Found (put f b a)) :
      (examine r (put f b a) s).duty=some (due r (put f b a)) := by
    change must r _ = _
    rw [must,(first_iff ..).mpr k]
    rfl
  rw [hi x l,hi y p,sameTerms r f b x y]
  exact ⟨rfl,rfl⟩

namespace Examples
open Tests
def mismatch := sent same ⟨5,1⟩ (give 40 20 (some (receipt 39)))
def badId := sent same ⟨5,1⟩ (give 40 20 (some {receipt 40 with uid:=12}))
def abstain : Pair := ⟨money 100,⟨.abstain,.work 6,1⟩,1⟩
def z := choose 40
def badParty := sent same ⟨5,1⟩ {give 40 20 none with start:=actor z 2}
def badTo := sent same ⟨5,1⟩ {give 40 20 none with start:={z with what:={z.what with to:=3}}}
def different := sent same ⟨5,1⟩ (give 100 20 none)
def tooLate := sent same ⟨5,1⟩
  {give 40 20 none with start:={z with time:=⟨5,1⟩}, offer:={(give 40 20 none).offer with time:=⟨5,1⟩}}

theorem repeat3618 (r : Rule) :
    (examine r before z).duty=some .yes ∧
    (examine r mismatch z).duty=some .yes ∧
    (examine r mismatch z).file=none ∧ (examine r mismatch z).mismatch=true ∧
    (examine r mismatch z).byTerms=some 1 ∧
    (examine r later z).file=some paid ∧ (examine r later z).duty=some .yes ∧
    paid.balance=⟨20,20,0⟩ ∧ paid.main=none := by
  cases r <;> repeat' first | apply And.intro | rfl

theorem limits (r : Rule) :
    (examine r badId z).duty=none ∧ (examine r badId z).file=none ∧
    (examine r different z).duty=some .no ∧
    (examine r badParty z).duty=some .no ∧ (examine r badTo z).duty=some .no ∧
    (examine .deadline tooLate z).duty=some .no ∧
    (examine .literal tooLate z).duty=some .yes := by
  cases r <;> repeat' first | apply And.intro | rfl

theorem narrow (r : Rule) :
    let f := base abstain ⟨5,0⟩ blank
    (examine r f z).byTerms=some 1 ∧ (examine r f z).duty=none ∧
    (examine r f z).file=none ∧ hasChoice f 1=none ∧
    holder (termsOf {same with authorized:=2}) {same with authorized:=2}=none := by
  intro f
  repeat' first | apply And.intro | rfl

end Examples
end Dogma.Optional.Filing.Nominal.Presentation
