import Dogma.AccidentEntries

set_option autoImplicit false
namespace Dogma.Gain.Accident.Entries
open One.GainReturn.Movement





inductive Scope where | allRights | sameAsset
  deriving DecidableEq,Repr

def selects (v : Scope) (z : Shift) (b : Bond) :=
  v==.allRights || b.object==z.asset

def queried (v : Scope) (f : File) (z : Shift) :=
  {f with debts:={f.debts with rights:=f.debts.rights.filter (selects v z)}}

def Excludes (v : Scope) (j : Inventory) (z : Shift) :=
  j.date=z.time ∧ j.complete=.yes ∧ ∀ b∈j.rights,
    (v=.allRights ∨ b.object=z.asset) → ¬ rightFor z b

def Enough (v : Scope) (f : File) (z : Shift) :=
  (f.identified=label z ∨ f.identified.flip=label z) ∧ Excludes v f.debts z ∧
    f.complete=.yes ∧ ∀ a∈f.checks, Separate z a

theorem queried_iff (v f z) : permitted z (queried v f z)=true ↔ Enough v f z := by
  simp [permitted_iff,Clear,queried,NoDebt,Enough,Excludes,List.mem_filter,selects]


def decideFor (v : Scope) (f : File) : Option Bond :=
  match f.episode with
  | .paidBy _ => title f
  | .mixed m => do
    let z ← mix m f.cut
    if permitted z (queried v f z) then some (claim z) else none

theorem scope_iff (v f b m) (e : f.episode=.mixed m) :
    decideFor v f=some b ↔
    ∃ z, Redistributed m f.cut z ∧ Enough v f z ∧ b=claim z := by
  rw [decideFor,e]
  cases j : mix m f.cut with
  | none => simp [←mix_iff,j]
  | some z =>
    cases k : permitted z (queried v f z) <;> simp [←mix_iff,←queried_iff,j,k]
    exact eq_comm

theorem actualWire (v f u) (e : f.episode=.paidBy u) :
    decideFor v f=title f := by simp [decideFor,e]

theorem strict (f : File) : decideFor .allRights f=title f := by
  have g (z) : queried .allRights f z=f := by
    have j (xs : List Bond) : xs.filter (selects .allRights z)=xs := by
      induction xs with
      | nil => rfl
      | cons x xs h => simp [List.filter,show selects .allRights z x=true from rfl,h]
    simp [queried,j]
  cases e : f.episode <;> simp [decideFor,e,title,observe]
  cases mix _ f.cut <;> simp [g]

theorem extendsStrict (v f b) (t : title f=some b) : decideFor v f=some b := by
  cases e : f.episode with
  | paidBy u => rw [actualWire v f u e,t]
  | mixed m =>
    rw [←strict,scope_iff .allRights f b m e] at t
    obtain ⟨z,h,⟨r,⟨d,c,o⟩,i,p⟩,w⟩ := t
    exact (scope_iff v f b m e).mpr ⟨z,h,⟨r,⟨d,c,fun y a _ => o y a (.inl rfl)⟩,i,p⟩,w⟩

theorem difference (f b m) (e : f.episode=.mixed m) :
    (decideFor .sameAsset f=some b ∧ title f≠some b) ↔
    ∃ z, Redistributed m f.cut z ∧ Enough .sameAsset f z ∧ b=claim z ∧
      ∃ d ∈ f.debts.rights, rightFor z d ∧ d.object≠z.asset := by
  rw [Ne,←strict,scope_iff _ _ _ m e,scope_iff _ _ _ m e]
  constructor
  · rintro ⟨⟨z,h,g,k⟩,miss⟩
    refine ⟨z,h,g,k,?_⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨r,⟨date,all,s⟩,i,p⟩ := g
    apply miss
    refine ⟨z,h,⟨r,⟨date,all,?_⟩,i,p⟩,k⟩
    intro d j _ w
    exact no ⟨d,j,w,fun o => s d j (.inr o) w⟩
  · rintro ⟨z,h,g,k,d,j,w,_⟩
    refine ⟨⟨z,h,g,k⟩,?_⟩
    rintro ⟨y,l,a,_⟩
    have u := Option.some.inj (((mix_iff ..).mpr h).symm.trans ((mix_iff ..).mpr l))
    subst y
    exact a.2.1.2.2 d j (.inl rfl) w

end Dogma.Gain.Accident.Entries
