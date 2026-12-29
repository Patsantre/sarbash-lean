import Dogma.GuaranteeClosingKnowledge


set_option autoImplicit false
namespace Dogma.Guarantee.End.Accord.Closing.Knowledge
inductive State where
  | stillOpen | notShown | duty (since : Moment)
  deriving DecidableEq, Repr
def observe (r : Reading) (d : Docket) : Option State := do
  let (z,_,_) ← report r d.file
  if !z then return .stillOpen
  match learns r d with
  | none => some .notShown
  | some t => some (.duty t)

theorem duty_iff (r d t) : observe r d=some (.duty t) ↔
    Fit r d.file ∧ Ended r d.file d.file.source.cut ∧ At r d t ∧
      ∀ u, At r d u → t.through u=true := by
  rw [←learns_iff]
  unfold observe report
  by_cases a : Fit r d.file
  · have u := (fit_iff ..).mpr a
    cases e : reasons r d.file d.file.source.cut <;> cases h : learns r d <;>
      simp [u,a,←reasons_iff,e,h]
  · simp [fit_iff,a]

inductive Performance where
  | onTime | late | waiting | missed
  deriving DecidableEq, Repr

abbrev Limit := Moment → Option Moment
def status (r : Reading) (d : Docket) (v : View) (b : Moment) :=
  if onTime r d v b then Performance.onTime else
  if d.letters.any (delivered r d v) then .late else
  if b.earlier d.file.source.cut then .missed else .waiting



def unresolved (r : Reading) (d : Docket) (t : Moment) :=
  d.records.any fun e => e.learned==.unknown && e.atTime.earlier t && known r d {e with learned:=.yes}
def coherent (d : Docket) :=
  let g := text d.file.source
  d.letters.all fun m =>
    !(m.guarantee==g.id && m.sender==g.parties.guarantor && m.aboutEnd) ||
      m.received.all (fun a => m.sent.through a)
def assess (r : Reading) (d : Docket) (v : View) (f : Limit) : Option Performance := do
  let some (.duty t) := observe r d | none
  let b ← f t
  if d.complete==.yes && coherent d && !unresolved r d t && t.through b then some (status r d v b) else none

theorem assessment (r d v f z) : assess r d v f=some z ↔
    ∃ t b, observe r d=some (.duty t) ∧ f t=some b ∧ d.complete=.yes ∧
      coherent d=true ∧ unresolved r d t=false ∧ t.through b=true ∧ status r d v b=z := by
  cases a : observe r d with
  | none => simp [assess,a]
  | some u =>
    cases u with
    | duty t => cases b : f t <;> simp [assess,a,b,and_assoc]
    | _ => simp [assess,a]

theorem missed_iff (r d v b) : status r d v b=.missed ↔
    (∀ m ∈ d.letters, delivered r d v m=false) ∧ b.earlier d.file.source.cut=true := by
  have u : d.letters.any (delivered r d v)=false ↔
      ∀ m ∈ d.letters, delivered r d v m=false := by
    rw [←Bool.not_eq_true,List.any_eq_true];simp
  cases h : d.letters.any (delivered r d v)
  · have k : onTime r d v b=false := by
      rw [←Bool.not_eq_true,onTime,List.any_eq_true]
      rintro ⟨m,e,y⟩
      have w := (u.mp h) m e
      simp [w] at y
    cases a : b.earlier d.file.source.cut <;> simp [status,h,k,←u,a]
  · cases a : onTime r d v b <;> simp [status,a,h,←u]

end Dogma.Guarantee.End.Accord.Closing.Knowledge
