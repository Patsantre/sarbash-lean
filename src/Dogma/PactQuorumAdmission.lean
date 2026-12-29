import Dogma.PactQuorumBallot

set_option autoImplicit false
namespace Dogma.Cession.Votes.PactQuorum
open PartnerPact (Reading Partners Creditors Exact Other)



structure Dossier where
  x : Target
  xs : List Person
  marks : List Mark
  background : { f : Facts // f.group = .ordinary ∧ f.approvals = [] } := ⟨{},rfl,rfl⟩
  ban : Ban.Situation := Trials.plain

def Dossier.facts (d : Dossier) : Facts :=
  {d.background.val with group := .ordinary, approvals := approvals d.x d.marks}



structure Clause where
  target : Target
  since : Moment
  effective : Bool
  quota : Quota
  deriving DecidableEq, Repr

inductive Rule where
  | partnership (reading : Reading)
  | joint (clause : Option Clause)
  deriving DecidableEq, Repr

def Live (x : Target) (c : Clause) :=
  c.target = x ∧ c.effective = true ∧ c.since.through x.move.date = true

def selected (x : Target) : Option Clause → Option Quota
  | none => none
  | some c => if c.target == x && c.effective && c.since.through x.move.date
              then some c.quota else none

theorem selected_iff (x a q) :
    selected x a = some q ↔ ∃ c, a = some c ∧ Live x c ∧ c.quota = q := by
  cases a with
  | none => simp [selected]
  | some c =>
    simp only [selected]
    split <;> simp_all [Live,and_assoc]

theorem fallback_iff (x a) :
    selected x a = none ↔ ¬ ∃ c, a = some c ∧ Live x c := by
  cases a with
  | none => simp [selected]
  | some c => simp [selected,Live,and_assoc]

def ballot (d : Dossier) (choice : Option Quota) : Option Bool :=
  let m := d.x.move
  let xs := others m d.xs
  let v := fun p => yes m p m.date d.facts.approvals
  if complete m d.xs && decide (m.debtor ∉ d.xs) then
    match choice with
    | none => some (xs.all v)
    | some q => if wellFormed xs q then some (tally v xs q) else none
  else none

def poll (d : Dossier) : Rule → Option Bool
  | .partnership v => PartnerPact.partners d.x.move d.xs v d.facts.approvals
  | .joint a => ballot d (selected d.x a)

def evaluate (d : Dossier) (rule : Rule) (t : Moment) : Option Bool :=
  (poll d rule).map fun v =>
    allowed d.x.right d.x.move t (bargain d.x d.marks) d.facts d.ban && v

def Valid (d : Dossier) : Rule → Prop
  | .partnership _ => Partners d.x.move d.xs
  | .joint a => Creditors d.x.move d.xs ∧
      ∀ c, a = some c → Live d.x c → LegalList (others d.x.move d.xs) c.quota

def Backed (d : Dossier) : Rule → Prop
  | .partnership v => ∀ p ∈ d.xs, p ≠ d.x.move.old →
      (v = .separate ∨ p ≠ d.x.move.next) → Witness d.x d.marks .vote p
  | .joint a =>
    (∃ c, a = some c ∧ Live d.x c ∧
      Support (Witness d.x d.marks .vote) (others d.x.move d.xs) c.quota) ∨
    (¬ (∃ c, a = some c ∧ Live d.x c)) ∧
      ∀ p ∈ d.xs, p ≠ d.x.move.old → Witness d.x d.marks .vote p

def Rest (d : Dossier) (t : Moment) :=
  Other d.x.right d.x.move t (bargain d.x d.marks) d.facts d.ban

theorem rest_both {d t} (h : Rest d t) : Both d.x d.marks := by
  obtain ⟨_,_,_,_,_,_,g,b,_⟩ := h
  exact ⟨(has_iff ..).mp g,(has_iff ..).mp b⟩

def Admitted (d : Dossier) (rule : Rule) (t : Moment) :=
  Valid d rule ∧ Rest d t ∧ Backed d rule

theorem creditor_iff (m xs) :
    (complete m xs && decide (m.debtor ∉ xs)) = true ↔ Creditors m xs := by
  simp [Creditors,group_iff,and_assoc]

private theorem joint_exact (d a) :
    Exact (poll d (.joint a)) (Valid d (.joint a)) (Backed d (.joint a)) := by
  have v (p) : yes d.x.move p d.x.move.date d.facts.approvals = true ↔
      Witness d.x d.marks .vote p := yes_iff ..
  simp only [poll,ballot,Valid,Backed]
  split
  · next g =>
    have cr := (creditor_iff ..).mp g
    cases sel : selected d.x a with
    | none =>
      have no := (fallback_iff ..).mp sel
      have u : ∀ c, a = some c → ¬ Live d.x c := fun c e h => no ⟨c,e,h⟩
      cases a <;> simp_all [Exact,others,List.all_eq_true,List.mem_filter]
    | some q =>
      obtain ⟨c,rfl,h,rfl⟩ := (selected_iff ..).mp sel
      simp only
      split
      · next k =>
        have ok := (wellFormed_iff ..).mp k
        have eq := tally_iff v (filtered cr.1 (· != d.x.move.old)) ok
        simp [Exact,cr,h,ok]
        exact eq
      · next k =>
        have bad := mt (wellFormed_iff ..).mpr k
        simp [Exact,cr,h,bad]
  · next g =>
    have bad := mt (creditor_iff ..).mpr g
    simp [Exact,bad]

theorem poll_exact (d rule) : Exact (poll d rule) (Valid d rule) (Backed d rule) := by
  cases rule with
  | joint a => exact joint_exact d a
  | partnership v =>
    simpa only [poll,Valid,Backed,PartnerPact.Agreement,Dossier.facts,vote_iff]
      using PartnerPact.partners_exact d.x.move d.xs v d.facts.approvals



theorem evaluate_iff (d rule t out) :
    evaluate d rule t = out ↔ PartnerPact.Result (Valid d rule) (Rest d t ∧ Backed d rule) out :=
  ((poll_exact d rule).combine
    (PartnerPact.other_iff d.x.right d.x.move t (bargain d.x d.marks) d.facts d.ban)).result out

theorem pass_iff (d rule t) :
    evaluate d rule t = some true ↔ Admitted d rule t := by
  simp only [evaluate_iff,PartnerPact.Result,true_iff,Admitted]

theorem contract_required {d rule t} (h : evaluate d rule t = some true) :
    Both d.x d.marks ∧ Matches d.x.right d.x.move ∧ d.x.move.date.through t = true := by
  have rest := ((pass_iff ..).mp h).2.1
  exact ⟨rest_both rest,rest.2.1,rest.1⟩


theorem inside (d : Dossier) (t) (i : d.x.move.next ∈ d.xs) :
    evaluate d (.partnership .separate) t = some true ↔
      evaluate d (.partnership .byContract) t = some true ∧
        Witness d.x d.marks .vote d.x.move.next := by
  rw [← vote_iff]
  exact PartnerPact.separate_iff d.x.right d.x.move t (bargain d.x d.marks)
    d.facts d.ban d.xs i



def legacy (d : Dossier) (t : Moment) (v : PartnerPact.Policy) (g : Group) :=
  PartnerPact.evaluate v d.x.right d.x.move t (bargain d.x d.marks)
    {d.facts with group := g} d.ban

theorem partnership_eq (d v t) :
    evaluate d (.partnership v) t =
      legacy d t (.partnership v) (.partnership d.xs) := rfl

theorem outside_eq (d : Dossier) (v t) (h : d.x.move.next ∉ d.xs) :
    (evaluate d (.partnership v) t).getD false =
      allowed d.x.right d.x.move t (bargain d.x d.marks)
        {d.facts with group := .partnership d.xs} d.ban :=
  PartnerPact.external_eq _ _ _ _ d.facts _ _ _ h

def encode : Condition → Option Quota
  | .all => none
  | .free => some {}
  | .only ps => some {required := ps}

private theorem fixed_ballot (d : Dossier) (a : Option Pact) :
    ballot d (encode (binding d.x.move a)) =
      PartnerPact.original d.x.move d.facts.approvals (.joint d.xs a) := by
  simp only [ballot,PartnerPact.original,voters]
  split
  · cases binding d.x.move a with
    | all => rfl
    | free => simp [encode,wellFormed,eligible,Many.distinct,members,tally]
    | only ps =>
      simp [encode,wellFormed,eligible,Many.distinct,members,tally,
        List.all_eq_true,others,List.mem_filter]
      split <;> simp_all
  · rfl


theorem fixed_eq (d : Dossier) (t a old)
    (same : selected d.x a = encode (binding d.x.move old)) :
    evaluate d (.joint a) t = legacy d t .original (.joint d.xs old) := by
  simp only [evaluate,poll,same,fixed_ballot]
  rfl

theorem allowed_eq (d : Dossier) (t a old)
    (same : selected d.x a = encode (binding d.x.move old)) :
    (evaluate d (.joint a) t).getD false =
      allowed d.x.right d.x.move t (bargain d.x d.marks)
        {d.facts with group := .joint d.xs old} d.ban := by
  rw [fixed_eq d t a old same,legacy,PartnerPact.original_eq]

def either (ps : List Person) : Quota := {pool := ps, minimum := 1}

theorem either_iff (P xs ps) : Support P xs (either ps) ↔ ∃ p ∈ ps, P p := by
  simp [Support,either,one,zero]

private theorem nominee_iff (m xs ps) :
    LegalList (others m xs) (either ps) ↔ PartnerPact.Nominees m xs ps := by
  have nz : 1 ≤ ps.length ↔ ps ≠ [] := by cases ps <;> simp
  simp [either,LegalList,Eligible,others,List.mem_filter,PartnerPact.Nominees,
    Many.Distinct.nil,nz,and_comm,and_left_comm,and_assoc]

private theorem either_ballot (d : Dossier) (a : PartnerPact.Alternative) :
    ballot d (if controls d.x.move a.fixed then some (either a.people) else none) =
      PartnerPact.alternative d.x.move d.xs a d.facts.approvals := by
  have single (xs ps : List Person) (v : Person → Bool) :
      tally v xs (either ps) = ps.any v := by
    apply Bool.eq_iff_iff.mpr
    have pos (ys : List Person) : 1 ≤ ys.length ↔ ∃ p, p ∈ ys := by
      cases ys with
      | nil => simp
      | cons p ps => exact ⟨fun _ => ⟨p,by simp⟩,fun _ => Nat.succ_le_succ (Nat.zero_le _)⟩
    simp [tally,either,pos,List.mem_filter,List.any_eq_true]
  have same : wellFormed (others d.x.move d.xs) (either a.people) =
      PartnerPact.candidates d.x.move d.xs a.people := by
    apply Bool.eq_iff_iff.mpr
    rw [wellFormed_iff,nominee_iff,PartnerPact.candidates_iff]
  cases e : controls d.x.move a.fixed <;>
    cases g : (complete d.x.move d.xs && decide (d.x.move.debtor ∉ d.xs)) <;>
    simp only [ballot,PartnerPact.alternative,e,g,same,single] <;> simp

theorem oneOf_eq (d : Dossier) (t a) (old : PartnerPact.Alternative)
    (same : selected d.x a =
      if controls d.x.move old.fixed then some (either old.people) else none) :
    evaluate d (.joint a) t = legacy d t (.oneOf old) (.joint d.xs none) := by
  simp only [evaluate,poll,same,either_ballot]
  rfl





theorem same_marks (d : Dossier) (s rule t)
    (eq : ∀ r p, Witness d.x s r p ↔ Witness d.x d.marks r p) :
    evaluate {d with marks := s} rule t = evaluate d rule t := by
  have wh (r p) : has d.x s r p = has d.x d.marks r p := by
    apply Bool.eq_iff_iff.mpr
    rw [has_iff,has_iff,eq]
  have vy (p) : yes d.x.move p d.x.move.date (approvals d.x s) =
      yes d.x.move p d.x.move.date (approvals d.x d.marks) := by
    apply Bool.eq_iff_iff.mpr
    rw [yes_iff,yes_iff,eq]
  cases rule <;> simp only [evaluate,poll,ballot,PartnerPact.partners,
    allowed,features,signedByAll,voters,permission,partialOK,Dossier.facts,bargain,wh,vy]

theorem duplicate (d : Dossier) (a : Mark) (i : a ∈ d.marks) (rule t) :
    evaluate {d with marks := a :: d.marks} rule t = evaluate d rule t := by
  apply same_marks
  intro r p
  have eq (b : Mark) : b ∈ a :: d.marks ↔ b ∈ d.marks := by
    rw [List.mem_cons]
    exact ⟨fun h => h.elim (fun e => e.symm ▸ i) id,Or.inr⟩
  simp only [Witness,eq]





theorem old_bound (m xs mode pact s t left right)
    (meet : ∀ p, PartnerPact.Assent m s p → PartnerPact.Assent m t p →
      PartnerPact.Assent m left p)
    (cover : ∀ p, PartnerPact.Assent m s p →
      PartnerPact.Assent m left p ∨ PartnerPact.Assent m right p)
    (hs : PartnerPact.poll m s mode (.joint xs pact) = some true)
    (ht : PartnerPact.poll m t mode (.joint xs pact) = some true) :
    PartnerPact.poll m left mode (.joint xs pact) = some true ∨
    PartnerPact.poll m right mode (.joint xs pact) = some true := by
  cases mode with
  | partnership => contradiction
  | original =>
    left
    simp only [PartnerPact.poll,PartnerPact.original] at *
    cases g : voters m (.joint xs pact) <;>
      simp [g,List.all_eq_true,PartnerPact.vote_iff] at hs ht ⊢
    exact fun p i => meet p (hs p i) (ht p i)
  | oneOf a =>
    cases pact with
    | some => contradiction
    | none =>
      simp only [PartnerPact.poll,(PartnerPact.alternative_exact ..).2] at hs ht ⊢
      obtain ⟨ok,h⟩ := hs
      rcases h with ⟨live,p,i,v⟩ | ⟨dead,all⟩
      · exact (cover p v).imp (fun j => ⟨ok,.inl ⟨live,p,i,j⟩⟩)
          (fun j => ⟨ok,.inl ⟨live,p,i,j⟩⟩)
      · have other := (ht.2.resolve_left fun k => dead k.1).2
        exact .inl ⟨ok,.inr ⟨dead,fun p i e => meet p (all p i e) (other p i e)⟩⟩





def Background (d : Dossier) (t : Moment) :=
  Other d.x.right d.x.move t ⟨d.x.move.old,d.x.move.next,true,true,d.x.amount⟩ d.facts d.ban

theorem rest_iff (d t) : Rest d t ↔ Background d t ∧ Both d.x d.marks := by
  have eq (b : Both d.x d.marks) :
      bargain d.x d.marks = ⟨d.x.move.old,d.x.move.next,true,true,d.x.amount⟩ := by
    simp [bargain,(has_iff ..).mpr b.1,(has_iff ..).mpr b.2]
  constructor
  · intro h
    have b := rest_both h
    unfold Rest at h
    rw [eq b] at h
    exact ⟨h,b⟩
  · rintro ⟨h,b⟩
    rw [Rest,eq b]
    exact h

def Voice (x : Target) (s : List Mark) (v : Reading) (p : Person) :=
  if p = x.move.old then Witness x s .give p
  else if p = x.move.next ∧ v = .byContract then Witness x s .take p
  else Witness x s .vote p



theorem all_voices (d : Dossier) (v t) :
    evaluate d (.partnership v) t = some true ↔
      Partners d.x.move d.xs ∧ Background d t ∧ Witness d.x d.marks .take d.x.move.next ∧
      ∀ p ∈ d.xs, Voice d.x d.marks v p := by
  rw [pass_iff,Admitted,rest_iff]
  simp only [Valid,Backed,Both]
  constructor
  · rintro ⟨ok,⟨bg,give,take⟩,h⟩
    refine ⟨ok,bg,take,fun p i => ?_⟩
    unfold Voice
    split
    · next e => exact e.symm ▸ give
    · next diff =>
      split
      · next e => exact e.1.symm ▸ take
      · next e =>
        apply h p i diff
        cases v with
        | separate => exact .inl rfl
        | byContract => exact .inr fun eq => e ⟨eq,rfl⟩
  · rintro ⟨ok,bg,take,h⟩
    refine ⟨ok,⟨bg,by simpa [Voice] using h _ ok.2.1,take⟩,fun p i diff need => ?_⟩
    have e : ¬(p = d.x.move.next ∧ v = .byContract) := by
      rintro ⟨n,rfl⟩
      exact (need.resolve_left (by decide)) n
    simpa only [Voice,if_neg diff,if_neg e] using h p i

theorem live_iff (d : Dossier) (c t) (live : Live d.x c) :
    evaluate d (.joint (some c)) t = some true ↔
      Creditors d.x.move d.xs ∧ LegalList (others d.x.move d.xs) c.quota ∧
      Background d t ∧ Both d.x d.marks ∧
      Support (Witness d.x d.marks .vote) (others d.x.move d.xs) c.quota := by
  rw [pass_iff,Admitted,rest_iff]
  simp [Valid,Backed,live,and_assoc]

theorem stale_party (d : Dossier) (rule t) (x : Target) (r : Role)
    (foreign : x ≠ d.x) (side : r = .give ∨ r = .take)
    (only : ∀ m ∈ d.marks, m.role = r → m.target = x) :
    evaluate d rule t ≠ some true := by
  intro h
  obtain ⟨g,b⟩ := (contract_required h).1
  rcases side with rfl | rfl
  · exact no_reuse foreign only g
  · exact no_reuse foreign only b

end Dogma.Cession.Votes.PactQuorum
