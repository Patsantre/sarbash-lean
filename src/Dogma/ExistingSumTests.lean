import Dogma.FutureSumTests
import Dogma.ExistingRemainder
set_option autoImplicit false
set_option synthInstance.maxSize 4300
set_option maxHeartbeats 7500000
set_option maxRecDepth 23000
namespace Dogma.Cession.Prospect.Named.General.Sums.Tests
open Prospect.Trials (injury ex wait8)
open Named.Tests (name matchIn note)
def agreed (n:=51) (later:=false) (m:=Meaning.outstanding) : Clause :=
  {clause n m with terms:={wait8 with agreed:=⟨11,8⟩,waitUntil:=some ⟨11,if later then 10 else 8⟩},
                   stage:=.agreement,scope:=.existing}
def endDate (n:=43) := {agreed n true with stage:=.transfer,scope:=.both,date:=⟨11,10⟩}
def shifted := file [ex 7 12,also 9 8]
def existing (w:=agreed) (j:=file) (x:=injury) (n:=63) :=
  (run w j x ⟨11,10⟩ ⟨11,11⟩ true .money n).map fun u =>
    (u.atStart.date.pos,u.acquired.date.pos,u.part.acquired.b.units,u.part.prior.b.units)
def extra (p:=9) := {other 51 with born:=⟨11,p⟩}

def separate := {agreed with wording:={agreed.wording with deal:=some 17}}
def together :=
  let e := extra 7
  {e with right:={e.right with b:={e.right.b with key:=9,deal:=17}}}

theorem earlier :
    existing=some (6,8,51,0) ∧
    existing (agreed 63 false .nominal)=some (6,8,51,0) ∧
    existing (agreed 63)=none ∧ existing (agreed 51 false .nominal)=none ∧
    existing (agreed 51 true) shifted=some (6,10,43,0) ∧
    existing (agreed 51 true) shifted injury 20=some (6,10,20,23) ∧
    existing endDate shifted=some (6,10,43,0) ∧
    existing (endDate 51) shifted=none ∧
    existing (agreed 43 true) shifted=none := by
  repeat' first | apply And.intro | rfl

theorem portfolio :
    existing (agreed 51 true) (file [ex 7 12] [extra])=some (6,10,51,0) ∧
    existing (endDate 51) (file [ex 7 12] [extra])=none ∧
    existing agreed (file [ex 7 12] [extra 7])=none ∧
    existing separate (file [ex 7 12] [extra 7])=some (6,8,51,0) ∧
    existing separate (file [ex 7 12] [together])=none ∧
    existing {separate with wording:={separate.wording with key:=some 7}}
      (file [ex 7 12] [together])=some (6,8,51,0) ∧
    existing {agreed with stage:=.birth}=none ∧
    existing {net with stage:=.agreement}=none ∧
    existing (agreed 51 true) (file [ex 8 12])=none ∧
    existing (agreed 51 true) (file [{ex 7 12 with uid:=wait8.id}])=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Prospect.Named.General.Sums.Tests
