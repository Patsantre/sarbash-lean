import Dogma.Forgiveness
set_option autoImplicit false
namespace Dogma.Mercy.Notice
open Forgiveness



inductive Window where | atBoundary | throughEnd
  deriving Repr, DecidableEq

def passed (v : Window) (last seen : Moment) :=
  match v with
  | .atBoundary => last.earlier seen
  | .throughEnd => last.through seen

def tag (v : Window) (b : Bond) (f : File) (seen t : Moment) :=
  if !t.through seen then Finding.unreceived
  else if f.message.what.harmsRights then .rightsHarmed
  else if objects b f seen then .objected
  else if passed v f.limit seen then .discharged t else .pending t

def readAt (v : Window) (b : Bond) (f : File) (seen : Moment) :=
  if proper b f seen then some ((f.delivery.map (tag v b f seen)).getD .unreceived)
  else none

theorem previous (b f s) :
    readAt .atBoundary b f s=review b f s := rfl

def Successful (v : Window) (b : Bond) (f : File) (s t : Moment) :=
  proper b f s=true ∧ f.delivery=some t ∧ t.through s=true ∧
  f.message.what.harmsRights=false ∧ ¬ Timely b f s ∧ passed v f.limit s=true

theorem discharge (v b f s t) :
    readAt v b f s=some (.discharged t) ↔ Successful v b f s t := by
  have a (u : Moment) : tag v b f s u=.discharged t ↔
      u=t ∧ u.through s=true ∧ f.message.what.harmsRights=false ∧
      ¬ Timely b f s ∧ passed v f.limit s=true := by
    rw [←objects_iff]
    unfold tag
    cases u.through s <;> cases f.message.what.harmsRights <;> cases objects b f s <;>
      cases passed v f.limit s <;> simp
  unfold readAt Successful
  cases proper b f s <;> cases f.delivery <;> simp [a]
  intro h;simp [h]

theorem stillOpen (v b f s t) :
    readAt v b f s=some (.pending t) ↔
      proper b f s=true ∧ f.delivery=some t ∧ t.through s=true ∧
      f.message.what.harmsRights=false ∧ ¬Timely b f s ∧ passed v f.limit s=false := by
  have a (u : Moment) : tag v b f s u=.pending t ↔
      u=t ∧ u.through s=true ∧ f.message.what.harmsRights=false ∧
      ¬ Timely b f s ∧ passed v f.limit s=false := by
    rw [←objects_iff]
    unfold tag
    cases u.through s <;> cases f.message.what.harmsRights <;> cases objects b f s <;>
      cases passed v f.limit s <;> simp
  unfold readAt
  cases proper b f s <;> cases f.delivery <;> simp [a]
  intro h;simp [h]

theorem objected (v b f s) :
    readAt v b f s=some .objected ↔ proper b f s=true ∧
      (∃ t,f.delivery=some t ∧ t.through s=true) ∧
      f.message.what.harmsRights=false ∧ Timely b f s := by
  rw [←objects_iff]
  unfold readAt
  cases proper b f s <;> cases f.delivery <;> simp
  rename_i t
  unfold tag
  cases t.through s <;> cases f.message.what.harmsRights <;> cases objects b f s <;>
    cases passed v f.limit s <;> simp

theorem sameApart (b f s) (h : f.limit≠s) :
    readAt .throughEnd b f s=review b f s := by
  rw [←previous]
  have eq : f.limit.through s=f.limit.earlier s := by simp [Moment.through,h]
  cases z : f.delivery <;> simp [readAt,tag,z,passed,eq]

theorem finalAt (b f since) (ready : proper b f f.limit=true)
    (delivered : f.delivery=some since) (before : since.through f.limit=true)
    (rights : f.message.what.harmsRights=false) :
    readAt .throughEnd b f f.limit=some (.discharged since) ↔ ¬Timely b f f.limit := by
  rw [discharge]
  simp [Successful,ready,delivered,before,rights,passed,Moment.through_iff]

theorem noNewObjection (last t u : Moment)
    (closed : last.through t=true) (future : t.earlier u=true) : u.through last=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [Moment.through_iff,Moment.before_iff] at *
  omega
end Dogma.Mercy.Notice
