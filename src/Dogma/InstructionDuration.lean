import Dogma.PersonalInstructionHistory



set_option autoImplicit false
namespace Dogma.Foreign.PersonalInstruction.Duration
open Actor PersonalOffer

inductive Rule where
  | order
  | throughOffer
  deriving Repr, DecidableEq

def applyTo : Rule → File → File
  | .order, f => f
  | .throughOffer, f => {f with grants:=f.grants.filter (consent f f.offered)}

def BothTimes (f : File) :=
  Mandate f ∧ Outsider f.frame ∧ f.frame.intact=true ∧
  ∃ z ∈ f.frame.directions, z.time.through f.offered=true ∧
    Instruction f.debt f.frame.proposal z ∧
    ((∃ g ∈ f.grants, Consent f f.offered g ∧ Consent f z.time g) ∨
     (∃ o ∈ f.obstacles, Forced f z.time o))

theorem span_iff (f) :
    Entrusted (applyTo .throughOffer f) f.offered ↔ BothTimes f := by
  unfold Entrusted BothTimes
  have k (t) :
      AuthorityAt (applyTo .throughOffer f) t ↔
      ((∃ g ∈ f.grants, Consent f f.offered g ∧ Consent f t g) ∨
       (∃ o ∈ f.obstacles, Forced f t o)) := by
    change ((∃ g ∈ f.grants.filter (consent f f.offered), Consent f t g) ∨
      (∃ o ∈ f.obstacles, Forced f t o)) ↔ _
    simp only [List.mem_filter,consent_iff,and_assoc]
  simp only [k]
  rfl

theorem includes {f} (h : BothTimes f) : Entrusted f f.offered := by
  obtain ⟨a,b,c,z,d,m,u,g⟩ := h
  refine ⟨a,b,c,z,d,m,u,?_⟩
  rcases g with ⟨r,j,_,w⟩|y
  · exact .inl ⟨r,j,w⟩
  · exact .inr y

def personal (v : Rule) (f : File) := Personal (applyTo v f) f.offered

theorem monotone {f} (h : personal .order f) : personal .throughOffer f := by
  rcases h with c|w|⟨m,e⟩
  · exact .inl c
  · exact .inr (.inl w)
  · exact .inr (.inr ⟨m,fun r => e (includes ((span_iff f).mp r))⟩)

theorem difference (f) :
    (¬personal .order f ∧ personal .throughOffer f) ↔
    (¬∃ c ∈ f.clauses, Named f c) ∧ Entrusted f f.offered ∧ ¬BothTimes f := by
  constructor
  · rintro ⟨n,h⟩
    rcases h with c|w|⟨m,e⟩
    · exact (n (.inl c)).elim
    · exact (n (.inr (.inl w))).elim
    · exact ⟨fun c => n (.inl c),
        Classical.byContradiction fun a => n (.inr (.inr ⟨m,a⟩)),fun k => e ((span_iff f).mpr k)⟩
  · rintro ⟨c,h,k⟩
    have w : ¬Personal f f.offered := fun j =>
      ((mandateDuty f f.offered h.1).mp j).elim c (fun l => l h)
    exact ⟨w,.inr (.inr ⟨h.1,fun e => k ((span_iff f).mp e)⟩)⟩

def compare (f : File) := (assess f,assess (applyTo .throughOffer f))

theorem joint_iff (f a b) : compare f=(some a,some b) ↔
    Conclusion f a ∧ Conclusion (applyTo .throughOffer f) b := by
  simp only [compare,Prod.mk.injEq,assess_iff]

theorem refused (f : File) (h : Ready f) :
    (Choice.decline ∉ options .listed (tender f) ∧
      Choice.decline ∈ options .listed (tender (applyTo .throughOffer f))) ↔
    (¬∃ c ∈ f.clauses, Named f c) ∧ Entrusted f f.offered ∧ ¬BothTimes f := by
  rw [(choices f h).1,(choices (applyTo .throughOffer f) h).1]
  exact difference f

theorem fixed (v f) :
    let a := applyTo v f
    a.frame=f.frame ∧ a.replies=f.replies ∧ a.subject=f.subject ∧ a.cut=f.cut ∧
    a.clauses=f.clauses ∧ a.obstacles=f.obstacles ∧ a.trust=f.trust := by
  cases v <;> repeat' first | apply And.intro | rfl

end Dogma.Foreign.PersonalInstruction.Duration
