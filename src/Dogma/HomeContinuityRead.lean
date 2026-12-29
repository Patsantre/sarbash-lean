import Dogma.HomeContinuity
set_option autoImplicit false
namespace Dogma.Foreign.HelperBasis.Continuity
open Actor PersonalOffer

def outcomes (v : Reading) (a : Case) (s : EndPoint) (j : Journal) :=
  (possible a).map fun d => evaluate v (file a d) s j

theorem outcomes_iff (v a s j r) :
    r ∈ outcomes v a s j ↔ ∃ d, Compatible a d ∧ evaluate v (file a d) s j = r := by
  rw [outcomes,List.mem_map]
  constructor
  · exact fun ⟨d,m,e⟩ => ⟨d,((possible_iff ..).mp m).2,e⟩
  rintro ⟨d,h,e⟩
  obtain ⟨u,m,g⟩ := represents h
  exact ⟨u,m,(sameQuestion _ _ _ _ _ _ g).trans e⟩

theorem report_iff (v a s j z) :
    some z ∈ outcomes v a s j ↔ ∃ d, Compatible a d ∧ Account v (file a d) s j z := by
  simp only [outcomes_iff,evaluate_iff]

def Complete (v : Reading) (a : Case) (s : EndPoint) (j : Journal) :=
  ∀ d, Compatible a d → ∃ z, Account v (file a d) s j z

theorem complete_iff (v a s j) :
    none ∉ outcomes v a s j ↔ Complete v a s j := by
  rw [outcomes_iff]
  constructor
  · intro e d h
    cases u : evaluate v (file a d) s j with
    | none => exact (e ⟨d,h,u⟩).elim
    | some z => exact ⟨_,(evaluate_iff ..).mp u⟩
  rintro q ⟨d,h,m⟩
  obtain ⟨z,k⟩ := q d h
  rw [(evaluate_iff ..).mpr k] at m
  cases m



def decideOn (v : Reading) (a : Case) (s : EndPoint) (j : Journal) (ask : Report → Bool) : Option Evidence :=
  let ys := outcomes v a s j
  if none ∈ ys then none else some (Evidence.conclude ys (fun o => o.any ask))

theorem decideOn_iff (v a s j ask b) :
    (decideOn v a s j ask).any (fun e => e.allows b) = true ↔
    Complete v a s j ∧ ∃ d r, Compatible a d ∧ Account v (file a d) s j r ∧ ask r = b := by
  rw [←complete_iff]
  unfold decideOn
  dsimp only
  split
  · rename_i e; simp [e,Option.any]
  rename_i e
  simp only [Option.any,Evidence.conclude_iff, and_iff_right e]
  constructor
  · rintro ⟨_|r,m,h⟩
    · exact (e m).elim
    obtain ⟨d,c,k⟩ := (report_iff ..).mp m
    exact ⟨d,r,c,k,h⟩
  rintro ⟨d,r,c,k,h⟩
  exact ⟨some r,(report_iff ..).mpr ⟨d,c,k⟩,h⟩

theorem observable (v a s j x y) {r z}
    (hx : Account v (file a x) s j r) (hy : Account v (file a y) s j z) :
    r.mode = z.mode ∧ r.reply = z.reply ∧ r.received = z.received := by
  have evalX := (evaluate_iff ..).mpr hx
  have evalY := (evaluate_iff ..).mpr hy
  have eq : (evaluate v (file a x) s j).map (fun u => (u.mode,u.reply,u.received)) =
      (evaluate v (file a y) s j).map (fun u => (u.mode,u.reply,u.received)) := by
    let f := file a x
    have q : (valid f && available (plain f) j.cut j.replies) = true :=
      Bool.and_eq_true _ _ |>.mpr ⟨(valid_iff ..).mpr hx.1,hx.2.1⟩
    have d : (valid (file a y) && available (plain (file a y)) j.cut j.replies) = true := q
    have u : single (visible (file a y) j) = single (visible (file a x) j) := rfl
    unfold evaluate
    simp only [d,u,show (valid (file a x) && available (plain (file a x)) j.cut j.replies) = true from q,if_true]
    cases single (visible (file a x) j) <;> rfl
  simpa [evalX,evalY] using eq

end Dogma.Foreign.HelperBasis.Continuity
