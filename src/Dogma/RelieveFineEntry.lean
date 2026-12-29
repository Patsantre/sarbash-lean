import Dogma.RelieveOnlyPenalty

set_option autoImplicit false
namespace Dogma.Redress.Cap.Relieve.OnlyPenalty

theorem paidBasis (h r v p o) (ok : evaluate h r v p=some o) : Actual h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,l,s,_⟩ := ((evaluate_iff ..).mp ok).1.1
  exact (actual_iff h).mp ((Bool.and_eq_true ..).mpr ⟨l,s⟩)


theorem correction (h e p o) :
    run h e p=some o ↔ e=.yes ∧ RecordOK h ∧ Actual h ∧ resolve h p=o := by
  cases a : verified h e
  · have bad : ¬(e=.yes ∧ Sound h) := mt (verified_iff ..).mpr (by simp [a])
    rw [run, if_neg (by simp [a])]
    exact ⟨(fun h => nomatch h),fun ⟨b,c,d,_⟩ => False.elim (bad ⟨b,c,d⟩)⟩
  · obtain ⟨b,c,d⟩ := (verified_iff ..).mp a
    rw [run, if_pos a]
    simp [b,c,d]

theorem necessary {h e r v p o} (ok : inspect h e r v p=some o) : Actual h := by
  unfold inspect at ok
  split at ok
  · exact ((correction ..).mp ok).2.2.1
  · split at ok
    · contradiction
    · exact paidBasis _ _ _ _ _ ok

theorem exclude (h e r v p) (bad : ¬ Actual h) : inspect h e r v p=none := by
  cases a : inspect h e r v p with
  | none => rfl
  | some o => exact False.elim (bad (necessary a))

theorem beforeOrAfter (h e r v p o) (z : h.file.loss.units=0) :
    inspect h e r v p=some o ↔ e=.yes ∧ Sound h ∧ o.damages=0 ∧
      Amount (MayLimitFine h) (charge h) (h.penalty.getD 0) o.fine ∧
      (o.inKind=true ↔ Nature.Eligible p h.suit h.file.cut) ∧
      o.by400=false ∧ (o.by401=true ↔ Prior401 h) := by
  rw [inspect,if_pos z,result]

theorem positive (h e r v p o) (z : 0 < h.file.loss.units) :
    inspect h e r v p=some o ↔ (e=.unknown ∨ e=.no) ∧ Permitted h r p o := by
  cases e <;> simp [inspect,Nat.ne_of_gt z,evaluate_iff]




def portion (h : Case) := {h with losses:=false}

def partFine (h : Case) (empty separate : Evidence) (p : Nature.Policy) :=
  if !h.losses || separate==Evidence.yes then
    (run (portion h) empty p).map Outcome.fine
  else none

theorem portion_iff (h e s p n) : partFine h e s p=some n ↔
    (h.losses = false ∨ s=.yes) ∧ e=.yes ∧ RecordOK (portion h) ∧ Actual h ∧
      Amount (MayLimitFine h) (charge h) (h.penalty.getD 0) n := by
  unfold partFine
  split <;> rename_i u
  · have gate : h.losses=false ∨ s=.yes := by simpa using u
    refine ⟨?_,?_⟩
    · intro m
      cases a : run (portion h) e p with
      | none => simp [a] at m
      | some o =>
        rw [a] at m
        have mn : o.fine=n := Option.some.inj m
        obtain ⟨b,⟨c,d⟩,_,f,_⟩ := (result ..).mp a
        rw [←mn]
        exact ⟨gate,b,c,d,f⟩
    · rintro ⟨_,b,c,d,w⟩
      have a := (correction (portion h) e p (resolve (portion h) p)).mpr ⟨b,c,d,rfl⟩
      rw [a]
      exact congrArg some ((fineAmount (portion h) ⟨c,d⟩ n).mp w)
  · have block : ¬(h.losses=false ∨ s=.yes) := by simpa using u
    exact ⟨(fun t => nomatch t),fun t => False.elim (block t.1)⟩
end Dogma.Redress.Cap.Relieve.OnlyPenalty
