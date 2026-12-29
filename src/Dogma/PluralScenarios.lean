import Dogma.PluralChronicle
import Dogma.PluralProjection




set_option autoImplicit false
set_option maxHeartbeats 4900000
namespace Dogma.Plural.External.Schedule
open Active

def Consistent (x : History) (es : List Letter) (ws : List Wire) (p : Portion.Pick) :=
  ∀ w∈ws,∀ b, dated x es w=some b → p w=b

def choices (x : History) (es : List Letter) : List Wire → List (List Wire)
  | [] => [[]]
  | w::ws =>
    let tail := choices x es ws
    match dated x es w with
    | some true => tail.map (w::·)
    | some false => tail
    | none => tail++tail.map (w::·)

theorem admits (x es ws p) (h : Consistent x es ws p) :
    ws.filter p∈choices x es ws := by
  induction ws with
  | nil => simp [choices]
  | cons w ws ih =>
    have g := ih (fun z m => h z (List.mem_cons_of_mem _ m))
    have q : w::ws.filter p ∈ (choices x es ws).map (w::·) :=
      List.mem_map.mpr ⟨_,g,rfl⟩
    cases b : dated x es w with
    | none =>
      rw [choices,b,Window.member,List.filter_cons]
      split
      · exact .inr q
      · exact .inl g
    | some a =>
      have y := h w (by simp) a b
      cases a <;> simp only [choices,b,List.filter_cons,y,Bool.false_eq_true,if_false,if_true] <;>
        first | exact g | exact q

def picked (ys : List Wire) (w : Wire) := decide (w∈ys)

theorem subsetCash (x es ws ys) (k : ys∈choices x es ws) (u) (a : u∈ys) : u∈ws := by
  induction ws generalizing ys with
  | nil => simp [choices] at k;simp [k] at a
  | cons w ws ih =>
    have b (zs : List Wire) (e : zs∈choices x es ws) (m : u∈w::zs) : u∈w::ws :=
      List.mem_cons.mpr ((List.mem_cons.mp m).imp_right (ih _ e))
    cases d : dated x es w with
    | none =>
      simp only [choices,d,Window.member,List.mem_map] at k
      rcases k with g|⟨z,h,rfl⟩
      · exact List.mem_cons_of_mem _ (ih _ g a)
      exact b _ h a
    | some v =>
      cases v
      · simp only [choices,d] at k
        exact List.mem_cons_of_mem _ (ih _ k a)
      · simp only [choices,d,List.mem_map] at k
        obtain ⟨z,h,rfl⟩ := k
        exact b _ h a

theorem kept (x es ws ys) (k : ys∈choices x es ws) (a : Trace.Admissible ws) :
    Consistent x es ws (picked ys) ∧ ws.filter (picked ys)=ys := by
  induction a generalizing ys with
  | nil => simp [choices] at k; simp [k,Consistent]
  | cons w ws _ fresh ih =>
    have n (z) (e : z∈choices x es ws) : w∉z := by
      intro g
      exact (fresh w (subsetCash _ _ _ _ e w g)).1 rfl
    have skip (z) (g : z∈choices x es ws) (u : dated x es w≠some true) :
        Consistent x es (w::ws) (picked z) ∧ (w::ws).filter (picked z)=z := by
      have h := ih _ g
      constructor
      · intro y a b q
        rcases List.mem_cons.mp a with rfl|m
        · cases b
          · simp [picked,n z g]
          · contradiction
        exact h.1 y m b q
      · rw [List.filter_cons,if_neg (by simp [picked,n z g]),h.2]
    have take (z) (g : z∈choices x es ws) (u : dated x es w≠some false) :
        Consistent x es (w::ws) (picked (w::z)) ∧ (w::ws).filter (picked (w::z))=w::z := by
      have h := ih _ g
      have eq (y) (m : y∈ws) : picked (w::z) y=picked z y := by
        have d : y≠w := fun e => (fresh y m).1 (congrArg Item.uid e.symm)
        simp [picked,d]
      have filter (ys) (m : ∀ y∈ys,y∈ws) :
          List.filter (picked (w::z)) ys=List.filter (picked z) ys := by
        induction ys with
        | nil => rfl
        | cons y ys io =>
          rw [List.filter_cons,List.filter_cons,eq y (m y (by simp)),
            io (fun i e => m i (List.mem_cons_of_mem _ e))]
      constructor
      · intro y a b q
        rcases List.mem_cons.mp a with rfl|m
        · cases b
          · contradiction
          · simp [picked]
        exact (eq y m).trans (h.1 y m b q)
      · rw [List.filter_cons,if_pos (by simp [picked]),filter ws (fun _ g => g),h.2]
    cases d : dated x es w with
    | none =>
      simp only [choices,d,Window.member,List.mem_map] at k
      rcases k with g|⟨z,h,rfl⟩
      · exact skip _ g (by simp [d])
      exact take _ h (by simp [d])
    | some b =>
      cases b
      · simp only [choices,d] at k
        exact skip _ k (by simp [d])
      · simp only [choices,d,List.mem_map] at k
        obtain ⟨z,h,rfl⟩ := k
        exact take _ h (by simp [d])

end Dogma.Plural.External.Schedule
