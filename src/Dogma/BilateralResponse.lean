import Dogma.BilateralRule

set_option autoImplicit false
namespace Dogma.SingleConform.TwoSides
open Standard Standard.Conform
variable {α : Type}



def rating (ts : List (Test α)) (a : α) :=
  if ts.any (fun t => t.view a == .no) then Evidence.no
  else if ts.all (fun t => t.view a == .yes) then .yes
  else if ts.any (fun t => t.view a == .conflict) then .conflict
  else .unknown

theorem bad_iff (ts) (a : α) :
    rating ts a = .no ↔ ∃ t ∈ ts, t.view a = .no := by
  simp only [rating,List.any_eq_true,beq_iff_eq]
  split
  next h => exact iff_of_true rfl h
  next h =>
    refine iff_of_false ?_ h
    split
    · decide
    · split <;> decide

theorem good_iff (ts) (a : α) : rating ts a = .yes ↔ Together ts a := by
  rw [both]
  simp only [rating,List.all_eq_true,List.any_eq_true,beq_iff_eq]
  split
  next h =>
    obtain ⟨t,u,e⟩ := h
    exact iff_of_false (by decide) fun g => by rw [g t u] at e; contradiction
  split
  next h => exact iff_of_true rfl h
  next h => split <;> simp [h]

theorem open_iff (ts) (a : α) :
    rating ts a = .unknown ↔
    (¬ ∃ t ∈ ts, t.view a = .no) ∧ ¬ Together ts a ∧
    ¬ ∃ t ∈ ts, t.view a = .conflict := by
  rw [both]
  simp only [rating,List.all_eq_true,List.any_eq_true,beq_iff_eq]
  split <;> rename_i u
  · simp [u]
  · split <;> rename_i h
    · exact iff_of_false (by decide) (fun z => z.2.1 h)
    · split
      next p => exact iff_of_false (by decide) (fun z => z.2.2 p)
      next p => exact iff_of_true rfl ⟨u,h,p⟩

def scope (ts : List (Test α)) (r : Role) := ts.filter (fun t => t.role == r)

theorem which (ts) (a : α) (r) :
    rating (scope ts r) a = .yes ↔ For ts r a := by
  simp [good_iff,both,scope,For,List.mem_filter]

structure Result where
  debtor : Evidence
  creditor : Evidence
  joint : Evidence
  misses : List (Person × Key × Origin)
  deriving Repr, DecidableEq

def inspect (b : Bond) (ts : List (Test α)) (w a : α) :=
  if mandate b ts w then
    some (Result.mk (rating (scope ts .debtor) a) (rating (scope ts .creditor) a)
      (rating ts a) (failures b ts a))
  else none

theorem result (b ts) (w a : α) (z) :
    inspect b ts w a = some z ↔ full b ts = true ∧ Together ts w ∧
      z.debtor = rating (scope ts .debtor) a ∧ z.creditor = rating (scope ts .creditor) a ∧
      z.joint = rating ts a ∧ z.misses = failures b ts a := by
  rw [inspect,Defects.if_result,mandate_iff]
  cases z
  simp only [Option.some.injEq,Result.mk.injEq,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    and_congr eq_comm (and_congr eq_comm (and_congr eq_comm eq_comm))

theorem agreement {b ts} {w a : α} {z} (h : inspect b ts w a = some z) :
    (z.joint = .yes ↔ z.debtor = .yes ∧ z.creditor = .yes) ∧
    (z.joint = .no ↔ ∃ p k o, (p,k,o) ∈ z.misses) := by
  obtain ⟨_,_,d,c,j,m⟩ := (result ..).mp h
  rw [j,d,c,m,good_iff,which,which,bad_iff]
  refine ⟨Iff.rfl,?_⟩
  constructor
  · rintro ⟨t,u,e⟩
    exact ⟨_,_,_,(target ..).mpr ⟨t,u,e,rfl,rfl,rfl⟩⟩
  · rintro ⟨p,k,o,v⟩
    obtain ⟨t,u,e,_⟩ := (target ..).mp v
    exact ⟨t,u,e⟩

theorem wrong {b ts} {w a : α} {z} (v) (h : inspect b ts w a = some z)
    (bad : z.joint = .no) :
    Instruction.Required v (ts.map item) (fun x => x ≠ a) := by
  obtain ⟨p,k,o,n⟩ := (agreement h).2.mp bad
  obtain ⟨f,g,_,_,_,m⟩ := (result ..).mp h
  rw [m] at n
  exact excludes v _ _ _ _ ((mandate_iff ..).mpr ⟨f,g⟩) p k o n

end Dogma.SingleConform.TwoSides
