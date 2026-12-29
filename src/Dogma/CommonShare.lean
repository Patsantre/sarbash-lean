import Dogma.ShareReadings


set_option autoImplicit false
namespace Dogma.Plural.Choice

abbrev Figures := List (Person × Option Ratio)

def tableFor (f : File) (s : SideKind) (r : Rule) : Figures :=
  (f.side s).ids.map (fun p => (p,entitlement f s p r))

def common (v f s d) := (rules v f s d).map (fun r => (r,tableFor f s r))

theorem common_iff (v f s d r ys) :
    (r,ys) ∈ common v f s d ↔ r ∈ rules v f s d ∧ ys = tableFor f s r := by
  simp [common]
  constructor
  · rintro ⟨_,h,rfl,e⟩; exact ⟨h,e.symm⟩
  · rintro ⟨h,e⟩; exact ⟨_,h,rfl,e.symm⟩

theorem retrieve (v f s d r p z) :
    (∃ ys, (r,ys) ∈ common v f s d ∧ (p,z) ∈ ys) ↔
    p ∈ (f.side s).ids ∧ (r,z) ∈ display v f s p d := by
  simp [common_iff,tableFor,choices,and_assoc,and_left_comm,and_comm]

theorem sameBasis (v f s d r p q x y) :
    (∃ ys, (r,ys) ∈ common v f s d ∧ (p,x) ∈ ys ∧ (q,y) ∈ ys) ↔
    p ∈ (f.side s).ids ∧ q ∈ (f.side s).ids ∧
      (r,x) ∈ display v f s p d ∧ (r,y) ∈ display v f s q d := by
  constructor
  · rintro ⟨ys,h,m,n⟩
    have a := (retrieve v f s d r p x).mp ⟨ys,h,m⟩
    have b := (retrieve v f s d r q y).mp ⟨ys,h,n⟩
    exact ⟨a.1,b.1,a.2,b.2⟩
  · rintro ⟨i,j,h,k⟩
    obtain ⟨ys,a,m⟩ := (retrieve v f s d r p x).mpr ⟨i,h⟩
    obtain ⟨zs,b,n⟩ := (retrieve v f s d r q y).mpr ⟨j,k⟩
    have e := ((common_iff ..).mp b).2.trans ((common_iff ..).mp a).2.symm
    exact ⟨ys,a,m,e ▸ n⟩

theorem privateAgreement (v f s) (a : Agreement) (h : a.scope = .proceeds) :
    common v f s (.known a) = common v f s .noException := by
  simp [common,rules,one,counts,h,extendsTo]

theorem ordinary (v f s) (valid : Frame f) :
    common v f s .noException =
      [(.equal,(f.side s).ids.map (fun p =>
        (p,some (Ratio.mk f.face (f.side s).ids.length))))] ∧
      0 < (f.side s).ids.length := by
  refine ⟨?_,Nat.zero_lt_succ _⟩
  simp only [common,rules,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,
    tableFor,entitlement,true_and,and_true]
  have aux (xs : List Person) (h : ∀ p ∈ xs, p ∈ (f.side s).ids) :
      xs.map (fun p => (p,defaultPart f s p)) =
      xs.map (fun p => (p,some (Ratio.mk f.face (f.side s).ids.length))) := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      have hm := h p (by simp)
      have tail := ih (fun q a => h q (by simp [a]))
      simp only [List.map_cons,tail,(default_iff f s p ⟨f.face,(f.side s).ids.length⟩).mpr ⟨valid,hm,rfl,rfl⟩]
  exact aux _ (fun _ z => z)

open Farm (split tenant)

def outcomes (f s d) := (common .externalBasis f s d).map Prod.snd

theorem conflictOfShares :
    outcomes tractor .holders (.disputed (split (.rights true))) =
      [[(20,some ⟨100,2⟩),(21,some ⟨100,2⟩)],[(20,some ⟨30,1⟩),(21,some ⟨70,1⟩)]] ∧
    [(20,some ⟨100,2⟩),(21,some ⟨70,1⟩)] ∉
      outcomes tractor .holders (.disputed (split (.rights true))) ∧
    outcomes tractor .holders (.known (split .proceeds)) =
      [[(20,some ⟨100,2⟩),(21,some ⟨100,2⟩)]] ∧
    outcomes house .payers (.known (tenant .regulation)) =
      [[(10,some ⟨70,1⟩),(11,some ⟨30,1⟩)]] ∧
    outcomes trio .payers .noException =
      [[(10,some ⟨100,3⟩),(11,some ⟨100,3⟩),(12,some ⟨100,3⟩)]] ∧
    outcomes tractor .holders .openText = [[(20,none),(21,none)]] := by decide

end Dogma.Plural.Choice
