import Dogma.Domain




set_option autoImplicit false
namespace Dogma.EndConsequences

inductive Channel where
  | direct | inferred | nature
  deriving DecidableEq, Repr

def channels : List Channel := [.direct, .inferred, .nature]

theorem member (k : Channel) : k ∈ channels := by cases k <;> decide



structure Rule where
  channel : Channel
  ref : Key
  value : Bool
  deriving DecidableEq, Repr




structure Inquiry where
  rules : List Rule := []
  checked : List Channel := []
  textComplete : Bool := false
  lawBar : Option Bool := none
  natureBar : Option Bool := none
  deriving DecidableEq, Repr

inductive Source where
  | rule (channel : Channel) (ref : Key)
  | agreement
  deriving DecidableEq, Repr

inductive Question where
  | coverage (channel : Channel)
  | wording | lawBar | natureBar
  deriving DecidableEq, Repr

inductive Term where
  | unknown | silent | blocked | unchecked | binding
  deriving DecidableEq, Repr



def status (i : Inquiry) (w : Option Bool) : Term :=
  if w.isNone then (if i.textComplete then .silent else .unknown)
  else if i.lawBar == some true || i.natureBar == some true then .blocked
  else if i.lawBar == some false && i.natureBar == some false then .binding
  else .unchecked

theorem blocked_iff (i w) : status i w = .blocked ↔
    w ≠ none ∧ (i.lawBar = some true ∨ i.natureBar = some true) := by
  by_cases h : i.lawBar = some true ∨ i.natureBar = some true
  · cases w <;> cases ht : i.textComplete <;> simp [status,ht,h]
  cases w <;> cases ht : i.textComplete <;> simp [status,ht,h]
  all_goals split <;> simp

theorem binding_iff (i w) : status i w = .binding ↔
    w ≠ none ∧ i.lawBar = some false ∧ i.natureBar = some false := by
  cases w <;> cases ht : i.textComplete <;> simp [status,ht]
  all_goals
    split
    · next h => rcases h with h|h <;> simp [h]
    · simp

def questions (i : Inquiry) (w : Option Bool) : List Question :=
  (channels.filter fun k => !decide (k ∈ i.checked)).map Question.coverage ++
  (if status i w == .unknown then [.wording] else []) ++
  (if status i w == .unchecked && i.lawBar.isNone then [.lawBar] else []) ++
  (if status i w == .unchecked && i.natureBar.isNone then [.natureBar] else [])

def Missing (i : Inquiry) (w : Option Bool) : Question → Prop
  | .coverage k => k ∉ i.checked
  | .wording => w = none ∧ i.textComplete = false
  | .lawBar => w ≠ none ∧ i.lawBar = none ∧ i.natureBar ≠ some true
  | .natureBar => w ≠ none ∧ i.natureBar = none ∧ i.lawBar ≠ some true

theorem question_iff (i w q) : q ∈ questions i w ↔ Missing i w q := by
  have iso (x : Option Bool) : x.isNone = true ↔ x = none := by cases x <;> simp
  have cut (p : Bool) (a b : Question) :
      a ∈ (if p then [b] else []) ↔ p = true ∧ a = b := by cases p <;> simp
  simp only [questions, Joint.append, List.mem_map, List.mem_filter, cut]
  simp only [Bool.and_eq_true, beq_iff_eq, iso, Bool.not_eq_true', decide_eq_false_iff_not]
  cases q <;> simp [Missing, member]
  · cases w <;> cases h : i.textComplete <;> simp [status,h]
    all_goals split <;> first | exact not_false | (split <;> simp)
  · by_cases h : i.lawBar = none
    · cases w <;> simp [status,h]
      split <;> simp_all
    simp [h]
  · by_cases h : i.natureBar = none
    · cases w <;> simp [status,h]
      split <;> simp_all
    simp [h]

def absences (i : Inquiry) :=
  channels.filter fun k => decide (k ∈ i.checked) && (i.rules.all fun r => r.channel != k)

def Absent (i : Inquiry) (k : Channel) :=
  k ∈ i.checked ∧ ∀ r ∈ i.rules, r.channel ≠ k

theorem absent_iff (i k) : k ∈ absences i ↔ Absent i k := by
  simp [absences,Absent,member,List.mem_filter,List.all_eq_true]



def noLaw (xs : List Channel) :=
  decide (Channel.direct ∈ xs) && decide (Channel.inferred ∈ xs)

def noPreset (xs : List Channel) :=
  noLaw xs && decide (Channel.nature ∈ xs)

theorem noLaw_iff (i) : noLaw (absences i) = true ↔
    Absent i .direct ∧ Absent i .inferred := by simp [noLaw,absent_iff]

theorem noPreset_iff (i) : noPreset (absences i) = true ↔ ∀ k, Absent i k := by
  simp only [noPreset,Bool.and_eq_true,noLaw_iff,decide_eq_true_eq,absent_iff]
  exact ⟨fun ⟨⟨d,f⟩,n⟩ k => by cases k <;> assumption,fun h => ⟨⟨h _,h _⟩,h _⟩⟩

def support (i : Inquiry) (w : Option Bool) (x : Bool) : List Source :=
  ((i.rules.filter fun r => r.value == x).map fun r => Source.rule r.channel r.ref) ++
  (if status i w == .binding && w == some x then [.agreement] else [])

def Cites (i : Inquiry) (w : Option Bool) (x : Bool) : Source → Prop
  | .rule k n => ⟨k,n,x⟩ ∈ i.rules
  | .agreement => w = some x ∧ i.lawBar = some false ∧ i.natureBar = some false

theorem source_iff (i w x s) : s ∈ support i w x ↔ Cites i w x s := by
  have cut (p : Bool) : s ∈ (if p then [Source.agreement] else []) ↔
      p = true ∧ s = .agreement := by cases p <;> simp
  simp only [support,Joint.append,List.mem_map,List.mem_filter,cut]
  simp only [Bool.and_eq_true,beq_iff_eq,binding_iff]
  cases s with
  | rule k n =>
    simp [Cites]
    constructor
    · rintro ⟨⟨a,b,c⟩,⟨m,rfl⟩,rfl,rfl⟩
      exact m
    · exact fun h => ⟨⟨k,n,x⟩,⟨h,rfl⟩,rfl,rfl⟩
  | agreement =>
    cases w <;> simp [Cites,and_assoc,and_comm,and_left_comm]


structure Report where
  positive : List Source
  negative : List Source
  absent : List Channel
  ask : List Question
  wording : Option Bool
  term : Term
  lawBar : Option Bool
  natureBar : Option Bool
  deriving DecidableEq, Repr

def inspect (i : Inquiry) (w : Option Bool) : Report :=
  ⟨support i w true, support i w false, absences i, questions i w, w, status i w,
    i.lawBar, i.natureBar⟩

def Report.reasons (r : Report) (x : Bool) := if x then r.positive else r.negative

theorem reasons_iff (i w x s) : s ∈ (inspect i w).reasons x ↔ Cites i w x s := by
  cases x <;> exact source_iff ..

def Report.evidence (r : Report) : Evidence :=
  match r.positive, r.negative with
  | [], [] => .unknown
  | [], _::_ => .no
  | _::_, [] => .yes
  | _::_, _::_ => .conflict

def Report.answers (r : Report) := r.evidence.options

theorem noOpposite (r : Report) (x : Bool) :
    x ∈ r.answers ↔ ∀ s, s ∉ r.reasons (!x) := by
  rw [Report.answers,Evidence.option_iff]
  cases x <;> cases p : r.positive <;> cases n : r.negative <;>
    simp [Report.evidence,Report.reasons,p,n,Evidence.allows]
  all_goals exact ⟨_,fun ne => (ne rfl).elim⟩

def Permitted (i : Inquiry) (w : Option Bool) (x : Bool) :=
  (∀ r ∈ i.rules, r.value = x) ∧
  (i.lawBar = some false → i.natureBar = some false → ∀ v, w = some v → v = x)

theorem answers_iff (i w x) : x ∈ (inspect i w).answers ↔ Permitted i w x := by
  simp only [noOpposite,reasons_iff,Permitted]
  have flip (a b : Bool) : a ≠ b → a = !b := by cases a <;> cases b <;> decide
  constructor
  · intro h
    constructor
    · rintro ⟨k,n,b⟩ m
      apply Decidable.byContradiction
      intro ne
      have e := flip b x ne
      rw [e] at m
      exact h (.rule k n) m
    · intro l a b he
      apply Decidable.byContradiction
      intro ne
      exact h .agreement ⟨(flip b x ne) ▸ he,l,a⟩
  · rintro ⟨h,g⟩ s a
    cases s with
    | rule k n =>
      have y : (!x) = x := h ⟨k,n,!x⟩ a
      cases x <;> contradiction
    | agreement =>
      change w = some (!x) ∧ _ at a
      have y := g a.2.1 a.2.2 _ a.1
      cases x <;> contradiction

theorem conflict_iff (i w) :
    (inspect i w).answers = [] ↔
      (∃ p, Cites i w true p) ∧ (∃ n, Cites i w false n) := by
  simp only [← source_iff]
  unfold inspect Report.answers Report.evidence
  cases support i w true <;> cases support i w false <;> simp [Evidence.options,Evidence.allows]
  exact ⟨⟨_,.inl rfl⟩,⟨_,.inl rfl⟩⟩




structure Completion (i : Inquiry) (w : Option Bool) (j : Inquiry) (v : Option Bool) : Prop where
  keep : ∀ r ∈ i.rules, r ∈ j.rules
  closed : ∀ r ∈ j.rules, r.channel ∈ i.checked → r ∈ i.rules
  text : w ≠ none ∨ i.textComplete = true → v = w
  law : ∀ b, i.lawBar = some b → j.lawBar = some b
  nature : ∀ b, i.natureBar = some b → j.natureBar = some b
  covered : ∀ k, k ∈ j.checked
  read : j.textComplete = true
  knownLaw : j.lawBar ≠ none
  knownNature : j.natureBar ≠ none

theorem complete_answers (i w x) :
    x ∈ (inspect i w).answers ↔ ∃ j v, Completion i w j v ∧ Permitted j v x := by
  rw [answers_iff]
  constructor
  · rintro ⟨h,t⟩


    let j := {i with
      checked := channels
      textComplete := true
      lawBar := some (i.lawBar.getD true)
      natureBar := some (i.natureBar.getD true)}
    have neg (a : Option Bool) : some (a.getD true) = some false → a = some false := by
      cases a <;> simp
    refine ⟨j,w,⟨fun _ a => a,fun _ a _ => a,fun _ => rfl,?_,?_,member,rfl,
      by simp [j],by simp [j]⟩,h,fun l n => t (neg _ l) (neg _ n)⟩
    · intro b e
      simp [j,e]
    · intro b e
      simp [j,e]
  · rintro ⟨j,v,c,h,t⟩
    refine ⟨fun r m => h r (c.keep r m),?_⟩
    intro l n b e
    have known : w ≠ none := by simp [e]
    exact t (c.law _ l) (c.nature _ n) b ((c.text (.inl known)).trans e)

theorem silent_iff (i w) :
    (noPreset (inspect i w).absent = true ∧ (inspect i w).term = .silent) ↔
      (∀ k, k ∈ i.checked) ∧ i.rules = [] ∧ w = none ∧ i.textComplete = true := by
  have ht : status i w = .silent ↔ w = none ∧ i.textComplete = true := by
    cases w <;> cases h : i.textComplete <;> simp [status,h]
    all_goals split <;> first | exact not_false | (split <;> simp)
  simp only [inspect,noPreset_iff,ht,Absent]
  constructor
  · rintro ⟨h,t⟩
    refine ⟨fun k => (h k).1,?_,t⟩
    cases z : i.rules with
    | nil => rfl
    | cons a as => exact False.elim ((h a.channel).2 a (by simp [z]) rfl)
  · rintro ⟨h,e,t⟩
    exact ⟨fun k => ⟨h k,by simp [e]⟩,t⟩

theorem silent_open (i w) (p : noPreset (inspect i w).absent = true)
    (s : (inspect i w).term = .silent) :
    (∀ x, x ∈ (inspect i w).answers) ∧ (∀ q, q ∉ (inspect i w).ask) := by
  obtain ⟨h,m,rfl,t⟩ := (silent_iff ..).mp ⟨p,s⟩
  constructor
  · intro x
    simp [answers_iff,Permitted,m]
  · intro q
    change q ∉ questions i none
    cases q <;> simp [question_iff,Missing,h,t]

end Dogma.EndConsequences
