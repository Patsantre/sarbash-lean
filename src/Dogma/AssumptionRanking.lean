import Dogma.AssumptionCompetition
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 26000
namespace Dogma.Assumption.Cost
open Life Life.Ledger Revision Integrated Mixed Compare.D Cession.Public



def selected (g : E.Grounds) (p : Path) :=
  (p==full.path || p==half.path) && decide (E.basis g p=.supported) &&
    g.priority.all (fun r => p==r)

def two (g : E.Grounds) (p : Path) :=
  (Integrated.evaluate (Tests.request (specimen (caseN 100 100) g p))).map fun report =>
    (report.answer.review 3 full.path,report.answer.review 3 half.path)

def joint (g : E.Grounds) (p : Path) :=
  if selected g p then some (two g p) else none

theorem selected_iff (g p out) :
    joint g p=some out ↔ (p=full.path ∨ p=half.path) ∧ E.basis g p=.supported ∧
      (∀ r, g.priority=some r → p=r) ∧ two g p=out := by
  have main : selected g p=true ↔ (p=full.path ∨ p=half.path) ∧
      E.basis g p=.supported ∧ (∀ r, g.priority=some r → p=r) := by
    cases e : g.priority <;> simp [selected,e,Option.all,and_assoc]
  unfold joint
  rw [←and_assoc,←and_assoc, and_assoc (a:=p=full.path ∨ p=half.path),←main]
  split <;> simp_all

theorem imposed (g p q u z a) (prior : g.priority=some a)
    (one : joint g p=some u) (other : joint g q=some z) :
    p=a ∧ q=a ∧ u=z ∧ E.basis g a=.supported := by
  obtain ⟨_,h,k,rfl⟩ := (selected_iff ..).mp one
  obtain ⟨_,_,l,rfl⟩ := (selected_iff ..).mp other
  have ep := k _ prior
  have eq := l _ prior
  rw [ep] at h
  exact ⟨ep,eq,by rw [ep,eq],h⟩

def firstRight := {compete with priority:=some full.path}
def firstShare := {compete with priority:=some half.path}
def excludedFirst := {splitFair with priority:=some full.path}
theorem chosen :
    joint compete full.path=some (.ok (.title full .missingTerm,.alternative half)) ∧
    joint compete half.path=some (.ok (.alternative full,.title half .missingTerm)) ∧
    joint firstRight full.path=some (.ok (.title full .missingTerm,.conditional half .displaced)) ∧
    joint firstShare half.path=some (.ok (.conditional full .displaced,.title half .missingTerm)) ∧
    joint firstRight half.path=none ∧ joint firstShare full.path=none ∧
    challenge full.path excludedFirst=.ok (.conditional full .excluded) ∧
    challenge half.path excludedFirst=.ok (.conditional half .displaced) ∧
    joint excludedFirst full.path=none ∧ joint excludedFirst half.path=none ∧
    joint splitFair half.path=some (.ok (.conditional full .excluded,.title half .missingTerm)) := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Cost
