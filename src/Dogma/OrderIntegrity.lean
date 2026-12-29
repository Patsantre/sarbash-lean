import Dogma.DatedParty
import Dogma.TenderTime
import Dogma.InternalBalance
set_option autoImplicit false
namespace Dogma.Actor
theorem brokenList (r : Frame) (bad : r.intact=false) (b : Bond) (accepted d : Bool) :
    r.assigned=false ∧ pairBalances r b accepted=none ∧ Defects.target r d=none := by
  simp [Frame.assigned,pairBalances,internal,aligned,Defects.target,bad]

theorem unrelatedId (r : Frame) (z : Item Order) (m : z∈r.directions)
    (e : z.time.through r.proposal.time=true) (u : z.uid=r.proposal.uid) :
    r.intact=false := by
  cases h : r.intact
  · rfl
  · have k := (((intact_iff ..).mp h).2 z (List.mem_filter.mpr ⟨m,e⟩)).1
    exact False.elim (k u)

theorem noInitiative (f : Replacement.Facts) (h : f.t.frame.intact=false) (v) :
    Replacement.initiative f=false ∧ Replacement.solution v f=.unreconciled := by
  simp [Replacement.initiative,Replacement.solution,Replacement.consistent,h]

namespace Trials
def mandate := instruction true false
def alien := {mandate with uid:=8,deal:=18,time:=⟨4,3⟩}
def crossed := {factory with directions:=[mandate,alien]}
def lost := {Defects.work with frame:={Defects.work.frame with
  proposal:={Defects.work.frame.proposal with uid:=6}}}
def doubled := {Defects.work with frame:={Defects.work.frame with directions:=[mandate,mandate]}}
def future := {Defects.notPerformed 7 11 with frame:={(Defects.notPerformed 7 11).frame with
  directions:=(Defects.notPerformed 7 11).frame.directions++[{mandate with time:=⟨12,2⟩}]}}
theorem appointment :
    factory.assigned=true ∧ pairBalances factory supplier true=some (0,0) ∧
    crossed.assigned=false ∧ pairBalances crossed supplier true=none ∧
    Defects.quality .context Defects.work=some 10 ∧
    Defects.quality .context lost=none ∧ Defects.quality .literal lost=none ∧
    Defects.quality .context doubled=none ∧ Defects.quality .literal doubled=none ∧
    Defects.absence future=some 10 ∧ Defects.because future Redress.Actors.Dated.appointment=some 10 := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Actor
