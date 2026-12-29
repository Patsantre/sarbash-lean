import Dogma.PactDeadline
set_option autoImplicit false
namespace Dogma.PactDeadline
open Cession Cession.Votes Cession.Votes.PactQuorum

def plain (a : Option Coalitions.Pact) : Plan :=
  { agreement := a.map fun b => { pact := b } }

def liftVerdict : Option Bool → Verdict
  | none => .invalid
  | some b => .decided b

private theorem externalPanel {d : Dossier} (out : d.x.move.next ∉ d.xs) :
    Panel d ↔ PartnerPact.Creditors d.x.move d.xs := by
  constructor
  · rintro ⟨⟨dist,old,n,_⟩,payer⟩
    exact ⟨dist,old,out,n,payer⟩
  · rintro ⟨dist,old,k,n,payer⟩
    exact ⟨⟨dist,old,n,fun e => k (e ▸ old)⟩,payer⟩

private theorem activeValid {d : Dossier} {b : Coalitions.Pact} (g : Coalitions.Applies d.x b) :
    Coalitions.Valid d (some b) ↔ PartnerPact.Creditors d.x.move d.xs ∧ Sound d ⟨b,.atMove,false⟩ := by
  have live (q) : Live d.x (Coalitions.term b q) := g
  unfold Coalitions.Valid
  rw [Coalitions.live g]
  constructor
  · rintro ⟨⟨c,i⟩,all⟩
    obtain ⟨q,j,rfl⟩ := List.mem_map.mp i
    refine ⟨(all _ i).1,fun e => ?_,fun w m => ?_⟩
    · change b.choices = [] at e
      rw [e] at j
      cases j
    · exact (all _ (List.mem_map.mpr ⟨w,m,rfl⟩)).2 _ rfl (live w)
  · rintro ⟨panel,ne,each⟩
    refine ⟨?_,fun c i => ?_⟩
    · change b.choices ≠ [] at ne
      cases e : b.choices with
      | nil => exact False.elim (ne e)
      | cons q qs => exact ⟨_,.head _⟩
    · obtain ⟨q,j,rfl⟩ := List.mem_map.mp i
      refine ⟨panel,?_⟩
      rintro c h _
      cases h
      exact each q j

private theorem noPact {d : Dossier} (out : d.x.move.next ∉ d.xs) (a)
    (new : select d (plain a) = none) (old : Coalitions.options d.x a = [none]) :
    (Valid d (plain a) ↔ Coalitions.Valid d a) ∧
    (Consent d (plain a) ↔ Coalitions.Wins d a) := by
  simp [Valid,Consent,← select_iff,new,externalPanel out,Coalitions.Valid,Coalitions.Wins,
    old,PactQuorum.Valid,Backed,Unanimous]

theorem unclocked {d : Dossier} (out : d.x.move.next ∉ d.xs) (a) :
    (Valid d (plain a) ↔ Coalitions.Valid d a) ∧
    (Consent d (plain a) ↔ Coalitions.Wins d a) := by
  cases a with
  | none => exact noPact out none rfl rfl
  | some b =>
    by_cases g : Coalitions.Applies d.x b
    · have s : select d (plain (some b)) = some ⟨b,.atMove,false⟩ :=
        (select_iff ..).mpr ⟨rfl,g⟩
      have eq : Voted d .atMove = Witness d.x d.marks .vote :=
        funext fun p => propext (atMove_iff d p)
      rw [activeValid g,Coalitions.anyQuota g]
      simp [Valid,Consent,← select_iff,s,externalPanel out,Backing,eq]
    · apply noPact out _ _ (Coalitions.fallback g)
      rw [absent_iff]
      rintro ⟨a,h,i⟩
      change some (Agreement.mk b .atMove false) = some a at h
      cases h
      exact g i



theorem previous (d : Dossier) (a t) (out : d.x.move.next ∉ d.xs) :
    evaluate d (plain a) t = liftVerdict (Coalitions.evaluate d a t) := by
  obtain ⟨v,c⟩ := unclocked out a
  have k : Settled d (plain a) := .inl out
  rw [evaluate_iff]
  cases e : Coalitions.evaluate d a t with
  | none =>
    rw [liftVerdict,Result,v]
    exact (Coalitions.evaluate_iff ..).mp e
  | some b =>
    simp only [liftVerdict,Result,v,c,k,implies_true,true_and]
    exact (Coalitions.evaluate_iff ..).mp e



theorem oldStable (d : Dossier) (s a t)
    (e : ∀ r p, Witness d.x s r p ↔ Witness d.x d.marks r p) :
    Coalitions.evaluate {d with marks := s} a t = Coalitions.evaluate d a t := by
  have eq (c : Option Clause) :
      (PactQuorum.poll {d with marks := s} (.joint c)).isSome =
        (PactQuorum.poll d (.joint c)).isSome := by
    apply Bool.eq_iff_iff.mpr
    rw [(poll_exact ..).1,(poll_exact ..).1]
    rfl
  simp only [Coalitions.evaluate,eq,same_marks d s _ t e]

private theorem sequence_ext (d : Dossier) (s) (e : ∀ m, m ∈ s ↔ m ∈ d.marks)
    (c ps prev) : Sequence {d with marks := s} c ps prev ↔ Sequence d c ps prev := by
  induction ps generalizing prev with
  | nil => simp [Sequence]
  | cons p ps ih => simp only [Sequence,e,ih,Timely]



theorem ledger_ext (d : Dossier) (s : List Mark) (r t)
    (e : ∀ m, m ∈ s ↔ m ∈ d.marks) :
    evaluate {d with marks := s} r t = evaluate d r t := by
  have wh (role p) : has d.x s role p = has d.x d.marks role p := by
    apply Bool.eq_iff_iff.mpr
    simp only [has_iff,Witness,e]
  have vy (p) : yes d.x.move p d.x.move.date (approvals d.x s) =
      yes d.x.move p d.x.move.date (approvals d.x d.marks) := by
    apply Bool.eq_iff_iff.mpr
    simp only [PactQuorum.yes_iff,Witness,e]
  have rest : Rest {d with marks := s} t ↔ Rest d t := by
    simp only [← rest_check,allowed,features,signedByAll,voters,permission,partialOK,
      Dossier.facts,bargain,wh,vy]
  have cons : Consent {d with marks := s} r ↔ Consent d r := by
    have eq (c) : Voted {d with marks := s} c = Voted d c := by
      funext p
      simp only [Voted,Timely,e]
    simp only [Consent,Backing,eq,sequence_ext d s e,Governs,Unanimous,Witness,e]
  have agree (y) : Result {d with marks := s} r t y ↔ Result d r t y := by
    cases y <;> simp only [Result,rest,cons] <;> rfl
  rw [evaluate_iff,agree,← evaluate_iff]

end Dogma.PactDeadline
