import Dogma.MixedEpisodes
import Dogma.DamagesChoice
import Dogma.Negative



set_option autoImplicit false
namespace Dogma.Redress.Shared.Division

structure Powers where
  jointAct : Motion
  growth : Bool
  mitigation : Bool
  deriving DecidableEq, Repr

def powers (v : Policy) (r : Bool) (a : Facts) (e : Episodes) : Powers :=
  ⟨if joint a e.breach then
    (if r && v.risk==Risk.permissive then .may else .must) else .neither,
    a.grewThroughCreditor && e.growth,
    a.reasonable && a.skipped && a.couldPrevent && (v.omitted==Omission.objective || e.omission)⟩

def overall (q : Powers) :=
  if q.jointAct==Motion.must then Motion.must
  else if q.jointAct==Motion.may || q.growth || q.mitigation then .may else .neither

theorem mixed (v r a e) : (powers v r a e).jointAct=.must ↔
    a.debtorCaused=true ∧ a.creditorCaused=true ∧ e.breach=true ∧
    (r=false ∨ v.risk=.corresponding) := by
  cases r <;> cases g : v.risk <;> simp [powers,joint,g,and_assoc] <;> split <;> simp
theorem softer (v r a e) : (powers v r a e).jointAct=.may ↔
    a.debtorCaused=true ∧ a.creditorCaused=true ∧ e.breach=true ∧
    r=true ∧ v.risk=.permissive := by
  cases r <;> cases g : v.risk <;> simp [powers,joint,g,and_assoc] <;> split <;> simp
theorem increases (v r a e) : (powers v r a e).growth=true ↔
    a.grewThroughCreditor=true ∧ e.growth=true := by simp [powers]
theorem saves (v r a e) : (powers v r a e).mitigation=true ↔
    a.reasonable=true ∧ a.skipped=true ∧ a.couldPrevent=true ∧
      (v.omitted=.objective ∨ e.omission=true) := by simp [powers,and_assoc]
theorem duty (v r a e b) : powers v r {a with priorDuty:=b} e=powers v r a e := rfl

theorem total (v r a e) : overall (powers v r a e)=splitPower v r a e := by
  unfold overall powers splitPower required
  cases k : joint a e.breach <;> cases r <;> cases u : v.risk <;>
    simp [k,u,Bool.or_assoc]



structure Assessment where
  breach : Incident
  loss : Loss
  date : Moment
  facts : Facts
  growth : Evidence
  omission : Evidence

  lot : Option (Injury.Restraint.Rule × Injury.Restraint.Terms × Injury.Restraint.Lot) := none
  deriving DecidableEq, Repr

structure Hearing where
  file : Fault.File
  loss : Loss
  assessment : Assessment
  hearing : Moment
  deriving DecidableEq, Repr

def violation (i : Incident) : Injury.Selection.Event :=
  ⟨i.debt,i.debt.key,i.event,i.kind⟩

def established (x : Hearing) :=
  let i := x.file.breach
  let a := x.assessment
  a.breach==i && a.loss==x.loss && x.loss.atTime.through a.date && a.date.through x.hearing &&
  (violation i).suitable && i.debt.debtor != i.debt.creditor &&
  (Fault.award .business .text x.file x.hearing x.loss).isSome

def Foundation (x : Hearing) :=
  let i := x.file.breach
  let a := x.assessment
  a.breach=i ∧ a.loss=x.loss ∧ x.loss.atTime.through a.date=true ∧ a.date.through x.hearing=true ∧
  ((i.debt.conduct=.doAct ∧ (i.kind=.missing ∨ i.kind=.defective)) ∨
    (i.debt.conduct=.abstain ∧ i.kind=.forbidden)) ∧ i.debt.debtor≠i.debt.creditor ∧
  Fault.liable (Fault.resolve .business .text x.file x.hearing)=.yes ∧
  Interest i x.hearing x.loss ∧ x.loss.id≠i.debt.key

theorem foundation (x) : established x=true ↔ Foundation x := by
  have k (z : Option Bond) : z.isSome=true ↔ ∃ b,z=some b := by cases z <;> simp
  simp [established,Foundation,k,Fault.attach,Injury.Selection.suitable_iff,violation,and_assoc]

def byRisk (x : Hearing) :=
  Fault.standard .business x.file.facts x.file.breach.event==Fault.Standard.risk
def admissible (x : Hearing) (e : Episodes) :=
  e.fits x.assessment.facts x.assessment.growth x.assessment.omission
def hear (v : Policy) (x : Hearing) :=
  if established x then (allEpisodes.filter (admissible x)).map
    (fun e => (e,powers v (byRisk x) x.assessment.facts e)) else []
def Witness (x : Hearing) (e : Episodes) :=
  let a := x.assessment
  Foundation x ∧ a.facts.blame.allows e.breach=true ∧
    a.growth.allows e.growth=true ∧ a.omission.allows e.omission=true

theorem authority (v x e q) : (e,q)∈hear v x ↔
    Witness x e ∧ powers v (byRisk x) x.assessment.facts e=q := by
  unfold hear
  cases h : established x <;> simp [List.mem_map,List.mem_filter,admissible,exhaustive,
    Episodes.fits,Witness,←foundation,h,and_assoc,and_left_comm,and_comm]

theorem previous (v x m) (h : Foundation x) :
    m∈(hear v x).map (fun z => overall z.2) ↔
    m∈alternatives v (byRisk x) x.assessment.facts x.assessment.growth x.assessment.omission := by
  simp [hear,(foundation ..).mpr h,alternatives,List.mem_map,List.mem_filter,admissible,total,Function.comp_def]

theorem risk (x : Hearing) (k : Key) (s : Fault.Standard) :
    let basis (b : Fault.Basis) := {x with file:={x.file with facts:={x.file.facts with basis:=b}}}
    byRisk (basis (.statute k s))=byRisk (basis (.pact k s)) ∧
      byRisk (basis (.pact k s))=(s==Fault.Standard.risk) := ⟨rfl,rfl⟩
end Dogma.Redress.Shared.Division
