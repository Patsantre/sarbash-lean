import Dogma.Conform



set_option autoImplicit false
namespace Dogma.Standard.Conform
variable {α : Type}
structure Question (α : Type) where
  subject : Priority.Subject
  sources : Priority.Record
  incompatible : Bool
  interpret : Priority.Tier → Priority.Rule → List (Demand α)

def reach (q : Question α) :=
  Priority.generalFor q.subject q.sources true q.incompatible

theorem fallback (q : Question α) (r) :
    reach q=.consider (.reached .obligation (.resolved r)) ↔
      Priority.At q.sources (Priority.hierarchy q.subject) .obligation (.resolved r) ∧
      (Priority.forbid q.subject=true → q.incompatible=false) := by
  simp [reach,Priority.application_iff]

def verify (v : Fallback) (xs : List (Demand α)) (acts : List α) (a : α) :=
  if accepts v xs a then Evidence.yes
  else if acts.any (accepts v xs) then .no else .unknown

def grade (v) (q : Question α) (acts : List α) (a : α) :=
  match reach q with
  | .consider (.reached t (.resolved r)) => verify v (q.interpret t r) acts a
  | .consider (.reached _ (.competing ..)) | .consider (.reached _ .incompatible) => .conflict
  | _ => .unknown

theorem proper (v) (q : Question α) (acts a) : grade v q acts a=.yes ↔
    ∃ t r, reach q=.consider (.reached t (.resolved r)) ∧ Fits v (q.interpret t r) a := by
  have h (xs : List (Demand α)) : verify v xs acts a=.yes ↔ Fits v xs a := by
    rw [←exact];unfold verify;split <;> simp_all <;> split <;> simp
  cases k : reach q with
  | consider z =>
    cases z with
    | reached t f => cases f <;> simp [grade,k,h,and_assoc]
    | exhausted => simp [grade,k]
  | _ => simp [grade,k]

theorem deviation (v) (q : Question α) (acts a) : grade v q acts a=.no ↔
    ∃ t r, reach q=.consider (.reached t (.resolved r)) ∧
      ¬Fits v (q.interpret t r) a ∧ ∃ b∈acts, Fits v (q.interpret t r) b := by
  have h (xs : List (Demand α)) : verify v xs acts a=.no ↔
      ¬Fits v xs a ∧ ∃ b∈acts, Fits v xs b := by
    have l : (acts.any (accepts v xs))=true ↔ ∃ b∈acts, Fits v xs b := by
      simp only [List.any_eq_true,exact]
    rw [←l,←exact]
    cases d : accepts v xs a <;> cases j : acts.any (accepts v xs) <;> simp [verify,d,j]
  cases k : reach q with
  | consider z =>
    cases z with
    | reached t f => cases f <;> simp [grade,k,h,and_assoc]
    | exhausted => simp [grade,k]
  | _ => simp [grade,k]

def assess (v : Fallback) (qs : List (Question α)) (acts : List α) (a : α) : Evidence :=
  if qs.any (fun q => grade v q acts a==.no) then .no
  else if qs.any (fun q => grade v q acts a==.conflict) then .conflict
  else if !qs.isEmpty && qs.all (fun q => grade v q acts a==.yes) then .yes
  else .unknown

theorem breach (v) (qs : List (Question α)) (acts a) : assess v qs acts a=.no ↔
    ∃ q∈qs, grade v q acts a=.no := by
  have truth (x y z : Bool) :
      (if x then Evidence.no else if y then .conflict else if z then .yes else .unknown)=.no ↔
        x=true := by cases x <;> cases y <;> cases z <;> decide
  unfold assess
  rw [truth]
  simp [List.any_eq_true]

theorem complete (v) (qs : List (Question α)) (acts a) : assess v qs acts a=.yes ↔
    (∃ q, q∈qs) ∧ ∀ q∈qs, grade v q acts a=.yes := by
  unfold assess
  have d (u : Evidence) (n : u≠.yes) (q) (m : q∈qs) (e : grade v q acts a=u) :
      ¬∀ r∈qs, grade v r acts a=.yes := fun all => n (e.symm.trans (all _ m))
  simp only [List.any_eq_true,beq_iff_eq,Bool.and_eq_true,Bool.not_eq_true',nonempty,List.all_eq_true]
  split
  · next h => obtain ⟨q,m,e⟩ := h; simp [d .no (by decide) q m e]
  split
  · next h => obtain ⟨q,m,e⟩ := h; simp [d .conflict (by decide) q m e]
  have final (x : Bool) : (if x then Evidence.yes else .unknown)=.yes ↔ x=true := by
    cases x <;> decide
  rw [final]
  simp only [Bool.and_eq_true,Bool.not_eq_true',nonempty,List.all_eq_true,beq_iff_eq]

end Dogma.Standard.Conform
