import Dogma.Freedom
set_option autoImplicit false
namespace Dogma.Freedom
open Shop



def street (f : Liberty.File) (xs : List (Limit Object)) (known : Bool) : Dossier Object :=
  ⟨⟨f.page.terms.operator,.shop f.page.terms.street f.page.terms.kind,
    ⟨f.page.throughDay,0⟩,true⟩,xs,known,false,Liberty.burden f⟩

def derived (f : Liberty.File) (xs : List (Limit Object)) (known : Bool) : Liberty.File :=
  {f with othersRespected:=conclusion (street f xs known) .right}

theorem unrestricted (f : Liberty.File) (xs known) :
    Liberty.liberty (derived f xs known) = some true ↔
    Ready (Liberty.observed f) ∧ f.agreed=false ∧ Respected (street f xs known) .right := by
  rw [Liberty.free,←liberty]
  rfl

theorem retail (f : Liberty.File) (xs known) :
    Liberty.liberty (derived f xs known) =
    if valid (Liberty.observed f) && !f.agreed then conclusion (street f xs known) .right
    else none := by
  have cq : Liberty.conclusion (derived f xs known)=Liberty.conclusion f := rfl
  unfold Liberty.liberty
  rw [cq]
  cases a : valid (Liberty.observed f) <;> cases b : f.agreed <;>
    cases t : f.lawfulClause <;> simp [Liberty.conclusion,decideCase,a,b,derived,t]

theorem allAnswers (f : Liberty.File) (xs known)
    (ok : Ready (Liberty.observed f)) (no : f.agreed=false) :
    Liberty.liberty f=Liberty.liberty (derived f xs known) ↔
      (f.othersRespected=some true ↔ Respected (street f xs known) .right) ∧
      (f.othersRespected=some false ↔ Invaded (street f xs known) .right) := by
  rw [retail,←liberty,←obstacle]
  have v := (ready_iff ..).mpr ok
  have c : Liberty.liberty f=f.othersRespected := by
    simp [Liberty.liberty,Liberty.conclusion,decideCase,v,no]
  rw [c,v,no]
  simp only [Bool.not_false,Bool.and_true,if_true]
  cases f.othersRespected with
  | none =>
    cases conclusion (street f xs known) .right with
    | none => simp
    | some b => cases b <;> simp
  | some a =>
    cases conclusion (street f xs known) .right with
    | none => cases a <;> simp
    | some b => cases a <;> cases b <;> simp

end Dogma.Freedom
