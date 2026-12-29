import Dogma.PactQuorumRisk



set_option autoImplicit false
namespace Dogma.Cession.Votes.PactQuorum.Coalitions

structure Pact where
  target : Target
  since : Moment
  effective : Bool
  choices : List Quota

def term (a : Pact) (q : Quota) : Clause := ⟨a.target,a.since,a.effective,q⟩

def options (x : Target) : Option Pact → List (Option Clause)
  | none => [none]
  | some a =>
    if a.target==x && a.effective && a.since.through x.move.date then
      a.choices.map (fun q => some (term a q))
    else [none]

def Applies (x : Target) (a : Pact) :=
  a.target=x ∧ a.effective=true ∧ a.since.through x.move.date=true

theorem live {x a} (h : Applies x a) :
    options x (some a) = a.choices.map (fun q => some (term a q)) := by
  simp only [options, if_pos (show (a.target==x && a.effective && a.since.through x.move.date)=true
    from by simpa only [Bool.and_eq_true,beq_iff_eq,and_assoc] using h)]

theorem fallback {x a} (h : ¬ Applies x a) : options x (some a) = [none] := by
  have k : ¬(a.target==x && a.effective && a.since.through x.move.date)=true := by
    simpa only [Applies,Bool.and_eq_true,beq_iff_eq,and_assoc] using h
  simp only [options,if_neg k]

def Valid (d : Dossier) (a : Option Pact) :=
  (∃ c, c∈options d.x a) ∧ ∀ c∈options d.x a, PactQuorum.Valid d (.joint c)

def Wins (d : Dossier) (a : Option Pact) :=
  ∃ c∈options d.x a, PactQuorum.Backed d (.joint c)

def Admitted (d : Dossier) (a : Option Pact) (t : Moment) :=
  Valid d a ∧ Rest d t ∧ Wins d a

def evaluate (d : Dossier) (a : Option Pact) (t : Moment) : Option Bool :=
  let cs := options d.x a
  if !cs.isEmpty && cs.all (fun c => (PactQuorum.poll d (.joint c)).isSome) then
    some (cs.any fun c => PactQuorum.evaluate d (.joint c) t == some true)
  else none

theorem ready (d a) :
    (!(options d.x a).isEmpty &&
      (options d.x a).all (fun c => (PactQuorum.poll d (.joint c)).isSome))=true ↔ Valid d a := by
  have ne (xs : List (Option Clause)) : (!xs.isEmpty)=true ↔ ∃ c, c∈xs := by
    cases xs with
    | nil => simp [List.isEmpty]
    | cons c cs => exact iff_of_true rfl ⟨c,.head _⟩
  simp only [Valid,Bool.and_eq_true,ne,List.all_eq_true,(poll_exact ..).1]

theorem passed (d a t) : evaluate d a t=some true ↔ Admitted d a t := by
  unfold evaluate Admitted
  dsimp only
  by_cases h : Valid d a
  · rw [if_pos ((ready ..).mpr h)]
    simp only [Option.some.injEq,List.any_eq_true,beq_iff_eq,
      pass_iff,PactQuorum.Admitted,h,true_and]
    constructor
    · rintro ⟨c,m,_,r,z⟩
      exact ⟨r,c,m,z⟩
    · rintro ⟨r,c,m,z⟩
      exact ⟨c,m,h.2 c m,r,z⟩
  · rw [if_neg (mt (ready ..).mp h)]
    simp [h]

theorem evaluate_iff (d a t x) :
    evaluate d a t=x ↔ PartnerPact.Result (Valid d a) (Rest d t ∧ Wins d a) x := by
  apply PartnerPact.Exact.result
  refine ⟨?_,passed ..⟩
  unfold evaluate
  dsimp only
  split
  · next g => exact iff_of_true rfl ((ready ..).mp g)
  · next g => exact iff_of_false (by decide) (mt (ready ..).mpr g)

theorem choice {d a t} (h : evaluate d a t=some true) :
    ∃ c∈options d.x a, PactQuorum.evaluate d (.joint c) t=some true := by
  obtain ⟨v,r,c,k,b⟩ := (passed ..).mp h
  exact ⟨c,k,(pass_iff ..).mpr ⟨v.2 c k,r,b⟩⟩

theorem agreement {d a t} (h : evaluate d a t=some true) :
    Both d.x d.marks ∧ Matches d.x.right d.x.move ∧ d.x.move.date.through t = true := by
  obtain ⟨_,_,k⟩ := choice h
  exact contract_required k

theorem noOptions (d a t) (h : Applies d.x a) (e : a.choices=[]) :
    evaluate d (some a) t=none := by simp [evaluate,live h,e,List.isEmpty]

theorem anyQuota {d : Dossier} {a : Pact} (h : Applies d.x a) :
    Wins d (some a) ↔ ∃ q∈a.choices,
      Support (Witness d.x d.marks .vote) (others d.x.move d.xs) q := by
  have act (q) : Live d.x (term a q) := h
  unfold Wins
  rw [live h]
  constructor
  · rintro ⟨c,m,z⟩
    obtain ⟨q,o,rfl⟩ := List.mem_map.mp m
    cases z with
    | inl l =>
      obtain ⟨w,z,_,e⟩ := l
      cases z
      exact ⟨q,o,e⟩
    | inr l => exact False.elim (l.1 ⟨_,rfl,act q⟩)
  · rintro ⟨q,m,k⟩
    exact ⟨_,List.mem_map.mpr ⟨q,m,rfl⟩,Or.inl ⟨_,rfl,act q,k⟩⟩

end Dogma.Cession.Votes.PactQuorum.Coalitions
