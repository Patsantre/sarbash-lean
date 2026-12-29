import Dogma.TermSeriesLaw
import Dogma.TermClusterTests
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
namespace Dogma.Conditions.Relation.TermSeries.Tests
open TermCluster.Tests (x fee foreign job part watch bill earlier later initial)
def model := {x with revised:=20}
def term := {part with changed:=.alter}
def sizes : Table := [(52,50)]
def agreement := signed model term watch sizes
def ask (w : Watch) (v := Source.commentary) := run v model term w sizes agreement
def twenty := {fee with units:=20}
def fifty := {TermCluster.Tests.balance with units:=50}
def changed : Cluster.Result := ⟨some (.act bill),some twenty,[fifty,job],none⟩

theorem simultaneous :
    ask earlier=some initial ∧ ask watch=some changed ∧ ask later=some changed ∧
    ask watch .quotation=some changed ∧
    changed.book model 71=[twenty,fifty,job,foreign] ∧
    ask {watch with entries:=[{bill with what:=.invoice 31 42 52}]}=some initial ∧
    ask {watch with entries:=[{bill with deal:=72}]}=some initial ∧
    ask {watch with full:=.unknown}=none ∧
    run .commentary model term watch [] (signed model term watch [])=
      some ⟨some (.act bill),some twenty,[TermCluster.Tests.balance,job],none⟩ := by
  repeat' first | apply And.intro | rfl

def agreed (p : Table) := run .commentary model term watch p (signed model term watch p)
theorem ids :
    agreed [(52,50),(52,45)]=none ∧ agreed [(52,50),(52,50)]=none ∧
    agreed [(51,15)]=none ∧ agreed [(55,50)]=none ∧ agreed [(52,70)]=none ∧
    agreed [(52,0)]=none ∧ agreed [(52,50),(53,2)]=
      some ⟨some (.act bill),some twenty,[fifty,{job with units:=2}],none⟩ ∧
    run .commentary model term watch [(52,49)] agreement=none ∧
    run .commentary {model with revised:=19} term watch sizes agreement=none ∧
    run .commentary model part watch sizes agreement=none := by
  repeat' first | apply And.intro | rfl

def half : File :=
  ⟨.yes,[((31,Cluster.document model term watch),sizes),
    ((42,Cluster.document model term watch),[(52,49)])]⟩

theorem twoSigners :
    run .commentary model term watch sizes half=none ∧
    run .commentary model term watch [(52,49)] half=none ∧
    run .commentary model term watch sizes {agreement with complete:=.unknown}=none ∧
    (∀ r, (Admissible .commentary model term watch sizes agreement ∧
      Outcome model term watch sizes r) ↔ r=changed) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro r
  rw [← run_iff]
  change some changed=some r ↔ r=changed
  simp [eq_comm]

end Dogma.Conditions.Relation.TermSeries.Tests
