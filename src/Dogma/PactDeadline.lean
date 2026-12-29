import Dogma.CoalitionsHistory




set_option autoImplicit false
namespace Dogma.PactDeadline
open Cession Cession.Votes Cession.Votes.PactQuorum

inductive Limit where
  | atMove
  | through (last : Moment)
  | before (last : Moment)
  deriving DecidableEq, Repr

structure Agreement where
  pact : Coalitions.Pact
  limit : Limit := .atMove
  ordered : Bool := false



inductive Inside where
  | byPact
  | extendDefault
  deriving DecidableEq, Repr

structure Plan where
  agreement : Option Agreement := none
  inside : Inside := .byPact

def Governs (d : Dossier) (r : Plan) (a : Agreement) :=
  r.agreement = some a ∧ Coalitions.Applies d.x a.pact

def select (d : Dossier) (r : Plan) : Option Agreement :=
  r.agreement.filter fun a => a.pact.target == d.x && a.pact.effective &&
    a.pact.since.through d.x.move.date

theorem select_iff (d r a) : select d r = some a ↔ Governs d r a := by
  unfold select Governs Coalitions.Applies
  cases r.agreement with
  | none => simp [Option.filter]
  | some b =>
    simp only [Option.filter]
    split <;> simp_all [and_assoc] <;> rintro rfl <;> assumption

theorem absent_iff (d r) : select d r = none ↔ ¬ ∃ a, Governs d r a := by
  simp only [← select_iff]
  cases select d r <;> simp



def within (c : Limit) (s : Moment) : Bool :=
  match c with
  | .atMove => true
  | .through b => s.through b
  | .before b => s.earlier b

def By (c : Limit) (s : Moment) : Prop :=
  match c with
  | .atMove => True
  | .through b => s.day < b.day ∨ s.day = b.day ∧ s.pos ≤ b.pos
  | .before b => s.day < b.day ∨ s.day = b.day ∧ s.pos < b.pos

theorem within_iff (c s) : within c s = true ↔ By c s := by
  cases c <;> simp [within,By,Moment.through_iff,Moment.before_iff]

def Timely (d : Dossier) (c : Limit) (p : Person) (m : Mark) :=
  m.target = d.x ∧ m.role = .vote ∧ m.person = p ∧
    (m.time.day < d.x.move.date.day ∨
      m.time.day = d.x.move.date.day ∧ m.time.pos ≤ d.x.move.date.pos) ∧ By c m.time

def Voted (d : Dossier) (c : Limit) (p : Person) :=
  ∃ m ∈ d.marks, Timely d c p m

def matchesVote (d : Dossier) (c : Limit) (p : Person) (m : Mark) :=
  m.target == d.x && m.role == .vote && m.person == p &&
    m.time.through d.x.move.date && within c m.time

def voted (d : Dossier) (c : Limit) (p : Person) :=
  d.marks.any (matchesVote d c p)

theorem mark_iff (d c p m) : matchesVote d c p m = true ↔ Timely d c p m := by
  simp [matchesVote,Timely,Moment.through_iff,within_iff,and_assoc]

theorem voted_iff (d c p) : voted d c p = true ↔ Voted d c p := by
  simp only [voted,Voted,List.any_eq_true,mark_iff]

theorem atMove_iff (d p) : Voted d .atMove p ↔ Witness d.x d.marks .vote p := by
  simp [Voted,Timely,By,Witness]

theorem neverLate {d c p} (h : Voted d c p) : Witness d.x d.marks .vote p := by
  obtain ⟨m,i,x,r,w,t,_⟩ := h
  exact ⟨m,i,x,r,w,t⟩



def follows (prev : Option Moment) (s : Moment) : Bool :=
  match prev with
  | none => true
  | some b => b.earlier s

def chain (d : Dossier) (c : Limit) : List Person → Option Moment → Bool
  | [], _ => true
  | p :: ps, prev => d.marks.any fun m =>
    matchesVote d c p m && follows prev m.time && chain d c ps (some m.time)

def Sequence (d : Dossier) (c : Limit) : List Person → Option Moment → Prop
  | [], _ => True
  | p :: ps, prev => ∃ m ∈ d.marks, Timely d c p m ∧
      (∀ b, prev = some b → b.day < m.time.day ∨ b.day = m.time.day ∧ b.pos < m.time.pos) ∧
      Sequence d c ps (some m.time)

theorem chain_iff (d c ps prev) : chain d c ps prev = true ↔ Sequence d c ps prev := by
  induction ps generalizing prev with
  | nil => simp [chain,Sequence]
  | cons p ps ih =>
    cases prev <;> simp [chain,Sequence,List.any_eq_true,mark_iff,follows,
      Moment.before_iff,ih,and_assoc]

def Panel (d : Dossier) :=
  PartnerPact.Partners d.x.move d.xs ∧ d.x.move.debtor ∉ d.xs

def panel (d : Dossier) :=
  Many.distinct d.xs && decide (d.x.move.old ∈ d.xs ∧ 2 ≤ d.xs.length ∧
    d.x.move.old ≠ d.x.move.next ∧ d.x.move.debtor ∉ d.xs)

theorem panel_iff (d) : panel d = true ↔ Panel d := by
  simp [panel,Panel,PartnerPact.Partners,Many.distinct_iff,and_assoc]

def Sound (d : Dossier) (a : Agreement) :=
  a.pact.choices ≠ [] ∧ ∀ q ∈ a.pact.choices, LegalList (others d.x.move d.xs) q

def sound (d : Dossier) (a : Agreement) :=
  !a.pact.choices.isEmpty && a.pact.choices.all (wellFormed (others d.x.move d.xs))

theorem sound_iff (d a) : sound d a = true ↔ Sound d a := by
  unfold sound Sound
  cases a.pact.choices <;> simp [List.isEmpty,List.all_eq_true,wellFormed_iff]

def Backing (d : Dossier) (a : Agreement) :=
  ∃ q ∈ a.pact.choices, Support (Voted d a.limit) (others d.x.move d.xs) q ∧
    (a.ordered = true → Sequence d a.limit q.required none)

def backing (d : Dossier) (a : Agreement) :=
  a.pact.choices.any fun q =>
    tally (voted d a.limit) (others d.x.move d.xs) q &&
      (!a.ordered || chain d a.limit q.required none)

theorem backing_iff {d a} (p : Panel d) (s : Sound d a) :
    backing d a = true ↔ Backing d a := by
  have u : Many.Distinct (others d.x.move d.xs) := filtered p.1.1 (· != d.x.move.old)
  have e (q) (i : q ∈ a.pact.choices) :=
    tally_iff (voted_iff d a.limit) u (s.2 q i)
  simp only [backing,Backing,List.any_eq_true,Bool.and_eq_true]
  apply exists_congr
  intro q
  apply and_congr_right
  intro i
  rw [e q i]
  cases a.ordered <;> simp [chain_iff]

def Unanimous (d : Dossier) :=
  ∀ p ∈ d.xs, p ≠ d.x.move.old → Witness d.x d.marks .vote p

def unanimous (d : Dossier) := (others d.x.move d.xs).all (has d.x d.marks .vote)

theorem unanimous_iff (d) : unanimous d = true ↔ Unanimous d := by
  simp [unanimous,Unanimous,others,List.all_eq_true,List.mem_filter,has_iff]

def Valid (d : Dossier) (r : Plan) :=
  Panel d ∧ ∀ a, Governs d r a → Sound d a

def Settled (d : Dossier) (r : Plan) :=
  d.x.move.next ∉ d.xs ∨ r.inside = .extendDefault ∨ ∃ a, Governs d r a

def Consent (d : Dossier) (r : Plan) :=
  (∃ a, Governs d r a ∧ Backing d a) ∨
    (¬ ∃ a, Governs d r a) ∧ Unanimous d

def Admitted (d : Dossier) (r : Plan) (t : Moment) :=
  Valid d r ∧ Settled d r ∧ Rest d t ∧ Consent d r

inductive Verdict where
  | invalid
  | unresolved
  | decided (value : Bool)
  deriving Repr, DecidableEq

def Result (d : Dossier) (r : Plan) (t : Moment) : Verdict → Prop
  | .invalid => ¬ Valid d r
  | .unresolved => Valid d r ∧ Rest d t ∧ ¬ Settled d r
  | .decided b => Valid d r ∧ (Rest d t → Settled d r) ∧ (b = true ↔ Rest d t ∧ Consent d r)



def evaluate (d : Dossier) (r : Plan) (t : Moment) : Verdict :=
  let a := select d r
  if panel d && (a.map (sound d)).getD true then
    if allowed d.x.right d.x.move t (bargain d.x d.marks) d.facts d.ban then
      if decide (d.x.move.next ∉ d.xs) || r.inside == .extendDefault || a.isSome then
        .decided ((a.map (backing d)).getD (unanimous d))
      else .unresolved
    else .decided false
  else .invalid

theorem valid_iff (d r) :
    (panel d && ((select d r).map (sound d)).getD true) = true ↔ Valid d r := by
  simp only [Valid,← select_iff]
  cases select d r <;> simp [panel_iff,sound_iff]

theorem settled_iff (d r) :
    (decide (d.x.move.next ∉ d.xs) || r.inside == .extendDefault ||
      (select d r).isSome) = true ↔ Settled d r := by
  simp only [Settled,← select_iff]
  cases select d r <;> simp [or_assoc]

theorem consent_iff {d r} (h : Valid d r) :
    ((select d r).map (backing d)).getD (unanimous d) = true ↔ Consent d r := by
  simp only [Consent,← select_iff]
  cases e : select d r with
  | none => simp [unanimous_iff]
  | some a => simp [backing_iff h.1 (h.2 a ((select_iff ..).mp e))]

theorem rest_check (d t) :
    allowed d.x.right d.x.move t (bargain d.x d.marks) d.facts d.ban = true ↔ Rest d t :=
  PartnerPact.other_iff _ _ _ _ d.facts _

theorem evaluate_iff (d r t y) : evaluate d r t = y ↔ Result d r t y := by
  unfold evaluate
  dsimp only
  by_cases h : Valid d r
  · rw [if_pos ((valid_iff ..).mpr h)]
    by_cases ok : Rest d t
    · rw [if_pos ((rest_check ..).mpr ok)]
      by_cases k : Settled d r
      · rw [if_pos ((settled_iff ..).mpr k)]
        cases y with
        | invalid | unresolved => simp [Result,h,k]
        | decided b =>
          simp only [Result,h,k,ok,true_and,implies_true,Verdict.decided.injEq]
          rw [Bool.eq_iff_iff,consent_iff h]
          exact iff_comm
      · rw [if_neg (mt (settled_iff ..).mp k)]
        cases y <;> simp [Result,h,k,ok]
    · rw [if_neg (mt (rest_check ..).mp ok)]
      cases y <;> simp [Result,h,ok,eq_comm]
  · rw [if_neg (mt (valid_iff ..).mp h)]
    cases y <;> simp [Result,h]

theorem passed (d r t) : evaluate d r t = .decided true ↔ Admitted d r t := by
  simp only [evaluate_iff,Result,Admitted,true_iff]
  exact ⟨fun ⟨v,k,b,c⟩ => ⟨v,k b,b,c⟩,fun ⟨v,k,b,c⟩ => ⟨v,fun _ => k,b,c⟩⟩



theorem barred {d r} (v : Valid d r) (ban : d.facts.ban = true) (t) :
    evaluate d r t = .decided false := by
  have k : ¬ Rest d t := by
    rintro ⟨_,_,_,_,_,_,_,_,h,_⟩
    simp [ban] at h
  simp [evaluate_iff,Result,v,k]

theorem governs_iff {d r a} (g : Governs d r a) (t) :
    evaluate d r t = .decided true ↔ Panel d ∧ Sound d a ∧ Rest d t ∧ Backing d a := by
  have k := (select_iff ..).mpr g
  simp [passed,Admitted,Valid,Settled,Consent,← select_iff,k,and_assoc]

theorem default_iff {d r} (absent : ¬ ∃ a, Governs d r a) (t) :
    evaluate d r t = .decided true ↔ Panel d ∧
      (d.x.move.next ∉ d.xs ∨ r.inside = .extendDefault) ∧ Rest d t ∧ Unanimous d := by
  have k := (absent_iff ..).mpr absent
  simp [passed,Admitted,Valid,Settled,Consent,← select_iff,k]



theorem constraints {d r t} (h : evaluate d r t = .decided true) :
    d.facts.ban = false ∧ Both d.x d.marks ∧ Matches d.x.right d.x.move ∧
    d.x.move.date.through t = true ∧
    (d.facts.byLaw = true → Witness d.x d.marks .vote d.x.move.debtor) := by
  have rest := ((passed ..).mp h).2.2.1
  have signed := rest_both rest
  obtain ⟨time,key,_,_,_,_,_,_,legal,perm,_⟩ := rest
  refine ⟨legal,signed,key,time,fun law => ?_⟩
  apply (PactQuorum.yes_iff ..).mp
  change yes d.x.move d.x.move.debtor d.x.move.date d.facts.approvals = true
  simpa [permission,law] using perm

end Dogma.PactDeadline
