import Dogma.AdvanceWorld


set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Cession.Cost.Advance.World

def Ordered (hs : List World) (qs : List Question) :=
  ∀ h ∈ hs, ∀ q ∈ qs, InOrder h q.slot q.time
def together (h : World) (qs : List Question) := ∀ q ∈ qs, Right h q
def safe (hs : List World) (qs : List Question) :=
  hs.all fun h => qs.all fun q => valid h q.slot q.time

theorem safe_iff (hs qs) : safe hs qs = true ↔ Ordered hs qs := by
  simp [Ordered,safe,valid_iff,List.all_eq_true]

def answer (hs : List World) (qs : List Question) : Option Evidence :=
  if safe hs qs then some (Evidence.conclude hs fun h =>
    qs.all fun q => question h q == some true) else none

theorem answer_iff (hs qs b) : (answer hs qs).any (fun v => v.allows b) = true ↔
    Ordered hs qs ∧ ∃ h ∈ hs, (together h qs ↔ b = true) := by
  have test (a : Bool) : a = b ↔ (a = true ↔ b = true) := by cases a <;> cases b <;> decide
  unfold answer
  split
  · rename_i h
    simp only [Option.any,Evidence.conclude_iff,(safe_iff ..).mp h,true_and,together]
    apply exists_congr
    intro a
    rw [test]
    simp only [List.all_eq_true,beq_iff_eq,yes]
  · rename_i h
    simp [Option.any,←safe_iff,h]

theorem orderGap (hs qs) : answer hs qs = none ↔ ¬ Ordered hs qs := by
  simp [answer,←safe_iff]



def models (hs : List World) (ps : List (Question × Bool)) :=
  if safe hs (ps.map Prod.fst) then
    some (hs.filter fun h => ps.all fun e => question h e.1 == some e.2)
  else none

theorem supports (hs ps h) :
    (∃ xs, models hs ps = some xs ∧ h ∈ xs) ↔
    Ordered hs (ps.map Prod.fst) ∧ h ∈ hs ∧
    ∀ q b, (q,b) ∈ ps → (Right h q ↔ b = true) := by
  unfold models
  split
  · rename_i g
    have a := (safe_iff ..).mp g
    have mem (xs : List World) : (∃ v, some xs = some v ∧ h ∈ v) ↔ h ∈ xs := by
      exact ⟨fun ⟨v,e,i⟩ => Option.some.inj e ▸ i,fun i => ⟨xs,rfl,i⟩⟩
    rw [mem]
    simp only [List.mem_filter,List.all_eq_true,
        beq_iff_eq,reports,a,true_and]
    constructor
    · rintro ⟨i,v⟩
      exact ⟨i,fun q b k => (v (q,b) k).2⟩
    rintro ⟨i,v⟩
    exact ⟨i,fun ⟨q,b⟩ k => ⟨a h i q (List.mem_map.mpr ⟨(q,b),k,rfl⟩),v q b k⟩⟩
  · rename_i g
    simp [←safe_iff,g]

theorem witness (hs qs) :
    (answer hs qs).any (fun v => v.allows true) = true ↔
    ∃ h xs, models hs (qs.map fun q => (q,true)) = some xs ∧ h ∈ xs := by
  rw [answer_iff]
  simp only [supports,List.map_map]
  have u : (Prod.fst ∘ fun q : Question => (q,true)) = id := rfl
  rw [u,List.map_id]
  constructor
  · rintro ⟨s,h,i,p⟩
    refine ⟨h,s,i,?_⟩
    intro q b e
    obtain ⟨r,j,k⟩ := List.mem_map.mp e
    cases k
    exact ⟨fun _ => rfl,fun _ => p.mpr True.intro q j⟩
  rintro ⟨h,s,i,p⟩
  exact ⟨s,h,i,fun _ => True.intro,fun _ q j => (p q true (List.mem_map.mpr ⟨q,j,rfl⟩)).mpr rfl⟩

theorem previous (hs qs) (s : ∀ h ∈ hs, Same h) :
    answer hs qs = Advance.answer hs qs := by
  have a : safe hs qs = (hs.all fun h => qs.all fun q => audit h.file q.time) := by
    apply Bool.eq_iff_iff.mpr
    simp only [safe,List.all_eq_true]
    exact forall_congr' fun h => forall_congr' fun i => by simp only [sameCheck (s h i)]
  have b : Evidence.conclude hs (fun h => qs.all fun q => question h q == some true) =
      Evidence.conclude hs (fun h => qs.all fun q =>
        may q.reading h.limit h.file q.slot q.time q.ask == some true) := by
    have any {f g : World → Bool} (e : ∀ w ∈ hs, f w = g w) :
        hs.any f = hs.any g := by
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true,List.any_eq_true]
      exact ⟨fun ⟨w,i,t⟩ => ⟨w,i,(e w i).symm.trans t⟩,
             fun ⟨w,i,t⟩ => ⟨w,i,(e w i).trans t⟩⟩
    unfold Evidence.conclude
    congr 1 <;> apply any <;> intro w j <;> simp only [sameQuestion (s w j)]
  simp only [answer,Advance.answer,a,b]

end Dogma.Cession.Cost.Advance.World
