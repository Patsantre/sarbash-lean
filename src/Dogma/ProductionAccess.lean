import Dogma.MissingMachine



set_option autoImplicit false
namespace Dogma.Injury.Production.Supply
open Plan

def assess (f : File) (d : Moment) :=
  if f.tradeKnown.through f.seen then
    evaluate f.job f.seen f.pact f.equipment f.switches (full f) d f.ordinary
  else Assessment.unresolved

theorem blocked (f d) :
    assess f d=.prevented d ↔
    f.tradeKnown.through f.seen=true ∧ full f=true ∧
      gap f.seen f.pact f.equipment f.job d=true := by
  unfold assess
  cases f.tradeKnown.through f.seen
  · simp
  simp only [if_true,negative,true_and]
  exact ⟨fun a => ⟨a.1,a.2.1⟩,fun a => ⟨a.1,a.2,excludes _ _ _ _ _ a.2⟩⟩

theorem initial (f) :
    assess f f.job.start=.prevented f.job.start ↔
      f.tradeKnown.through f.seen=true ∧ lacks f=true := by
  simp only [blocked,lacks,Bool.and_eq_true,and_assoc]

theorem supported (f n) :
    assess f f.job.start=.supported n ↔
    f.tradeKnown.through f.seen=true ∧ Covers f.seen f.pact f.equipment f.job f.switches ∧
    Value.reaches f.ordinary n ∧ ∀ k, Value.reaches f.ordinary k → n≤k := by
  unfold assess
  cases f.tradeKnown.through f.seen
  · simp
  simp only [if_true,true_and]
  exact Plan.positive ..

theorem onMachine (f n) (m : f.missing=.machine) (a : loss f=some n) :
    assess f f.job.start=.prevented f.job.start := by
  obtain ⟨_,_,g,t,_⟩ := (occasion ..).mp a
  rw [difference,m] at g
  exact (initial ..).mpr ⟨t,g⟩
end Dogma.Injury.Production.Supply
