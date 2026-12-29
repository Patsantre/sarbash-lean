import Dogma.MeansCorrespondence
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Secondary.Means.Instant
open Offset




def ends (f : Form) :=
  (if f.extraZero then [0] else []) ++
    (if f.block.lo ≤ f.block.hi then [f.block.lo,f.block.hi] else [])

def answerAt (n z : Nat) := decide (n ≤ z)

theorem ends_iff (f : Form) (n : Nat) (b : Bool) :
    (∃ x ∈ ends f, answerAt n x=b) ↔ ∃ z, f.allows z=true ∧ answerAt n z=b := by
  have e (x : Nat) : x ∈ ends f ↔ (f.extraZero=true ∧ x=0) ∨
      f.block.lo ≤ f.block.hi ∧ (x=f.block.lo ∨ x=f.block.hi) := by
    unfold ends
    cases f.extraZero <;> by_cases a : f.block.lo ≤ f.block.hi <;> simp [a]
  simp only [e,Form.allows,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨z,(k|⟨m,h⟩),q⟩
    · exact ⟨z,Or.inl k,q⟩
    · exact ⟨z,Or.inr (by omega),q⟩
  · rintro ⟨z,(k|h),q⟩
    · exact ⟨z,Or.inl k,q⟩
    · cases b
      · refine ⟨f.block.lo,Or.inr ⟨by omega,Or.inl rfl⟩,?_⟩
        simp [answerAt] at q ⊢;omega
      · refine ⟨f.block.hi,Or.inr ⟨by omega,Or.inr rfl⟩,?_⟩
        simp [answerAt] at q ⊢;omega

def atoms : Opinion → List Nat
  | .journalGap => []
  | .absent _ => [0]
  | .found r => ends r.maySeek

def allAmounts (rows : List (Choice × Opinion)) := rows.bind (fun x => atoms x.2)

def ask (v : View) (a : Docket) (t : Moment) (n : Nat) : Option Evidence := do
  let rows ← consult v a t
  if n=0 ∨ (rows.any (fun y => y.2==.journalGap))=true then none else
    some (Evidence.conclude (allAmounts rows) (answerAt n))

def NoGap (rows : List (Choice × Opinion)) := ∀ c, (c,.journalGap) ∉ rows

theorem ask_iff (v : View) (a : Docket) (t : Moment) (n : Nat) (e : Evidence) :
    ask v a t n=some e ↔ ∃ rows, consult v a t=some rows ∧ 0<n ∧ NoGap rows ∧
      Evidence.conclude (allAmounts rows) (answerAt n)=e := by
  have g (rows : List (Choice × Opinion)) :
      (rows.any (fun y => y.2==.journalGap))=true ↔ ∃ c, (c,.journalGap) ∈ rows := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨⟨c,o⟩,m,h⟩
      have k : o=Opinion.journalGap := (beq_iff_eq ..).mp h
      exact ⟨c,k ▸ m⟩
    · rintro ⟨c,h⟩;exact ⟨_,h,by simp⟩
  simp only [ask,bind,Option.bind_eq_some]
  apply exists_congr; intro rows
  apply and_congr_right;intro _
  split
  · rename_i h
    constructor
    · intro k;cases k
    · rintro ⟨p,u,_⟩
      rcases h with z|k
      · omega
      · obtain ⟨c,x⟩ := (g rows).mp k;exact False.elim (u c x)
  · rename_i h
    have u : NoGap rows := fun c k => h (Or.inr ((g rows).mpr ⟨c,k⟩))
    have p : 0<n := Nat.pos_of_ne_zero (fun e => h (Or.inl e))
    simp [u,p]

theorem answers (v : View) (a : Docket) (t : Moment) (n : Nat) (e : Evidence)
    (h : ask v a t n=some e) (b : Bool) : e.allows b=true ↔
    (b=false ∧ ∃ c s, Known a c ∧ c.path.owns=false ∧ Quota.account v.quota v.law a t c.path=some s) ∨
    (∃ c z, Permitted v a t c z ∧ answerAt n z=b) := by
  obtain ⟨rows,k,p,_,rfl⟩ := (ask_iff ..).mp h
  obtain ⟨m,f,_⟩ := (consult_iff ..).mp k
  rw [Evidence.conclude_iff]
  constructor
  · rintro ⟨x,mx,q⟩
    obtain ⟨⟨c,y⟩,k',m'⟩ := Joint.collect.mp mx
    cases y with
    | journalGap => simp [atoms] at m'
    | absent actual =>
      have u : x=0 := by simpa [atoms] using m'
      obtain ⟨g,j,_,l⟩ := (opinion_iff _ _ _ _ k _ _).mp k'
      cases i : Quota.account v.quota v.law a t c.path <;> cases own : c.path.owns <;> simp [opinion,i,own] at l
      refine Or.inl ⟨?_,c,_,g,own,i⟩
      rw [←q,u];simp [answerAt];omega
    | found r =>
      obtain ⟨z,l,o⟩ := (ends_iff r.maySeek n b).mp ⟨x,m',q⟩
      exact Or.inr ⟨c,z,(correspondence _ _ _ _ k _ _).mp ⟨r,k',l⟩,o⟩
  · rintro (⟨rfl,c,s,g,o,j⟩|⟨c,z,r,u⟩)
    · have l := (opinion_iff _ _ _ _ k c (.absent (observed a.facts s))).mpr
        ⟨g,m,f,by simp [opinion,j,o]⟩
      exact ⟨0,Joint.collect.mpr ⟨_,l,by simp [atoms]⟩,by simp [answerAt];omega⟩
    · obtain ⟨r,k',l⟩ := (correspondence _ _ _ _ k _ _).mpr r
      obtain ⟨x,g,o⟩ := (ends_iff r.maySeek n b).mpr ⟨z,l,u⟩
      exact ⟨x,Joint.collect.mpr ⟨_,k',g⟩,o⟩
end Dogma.Secondary.Means.Instant
