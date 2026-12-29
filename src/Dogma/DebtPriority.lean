import Dogma.Proportion


set_option autoImplicit false
namespace Dogma.Destination

inductive Path where | context | securityOnly | timeOnly
  deriving Repr, DecidableEq
inductive Cause where
  | appointed | unsecured | maturity | creation | alignedCalendar
  | equalTerms | equalBirth | isolatedTie | equalCalendar | soleRemainder
  deriving Repr, DecidableEq
inductive Problem where
  | accounts | missingDirection | contradiction | law | agreement | needExceptionFacts
  | allSecured | noSecurityPriority | differentClocks | datesNotDue | equalWithoutTerm
  | partialTie | fraction | carry | badGroup | noProgress
  deriving Repr, DecidableEq
structure Rule where
  view : View := explanation
  path : Path := .context
  calendar : Bool := false
  birthTie : Bool := true
  futureTie : Bool := true
  isolatedTie : Bool := false
  subgroup : Bool := false
  recycle : Bool := false
  subgroupClock : Bool := false
  recheckSole : Bool := false
  deriving Repr, DecidableEq

structure ExceptionFacts where
  statute : Evidence
  contract : Evidence
  deriving Repr, DecidableEq
def plain : ExceptionFacts := ⟨.no,.no⟩

def barrier (x : ExceptionFacts) : Option Problem :=
  if x.statute == .conflict || x.contract == .conflict then some .contradiction
  else if x.statute == .yes then some .law
  else if x.contract == .yes then some .agreement
  else if x.statute == .unknown || x.contract == .unknown then some .needExceptionFacts
  else none

theorem barrier_iff (x : ExceptionFacts) :
    barrier x = none ↔ x.statute = .no ∧ x.contract = .no := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> decide

def front (es : List Entry) :=
  if es.any (fun e => !e.secured) then es.filter (fun e => !e.secured) else es

def Preferred (es : List Entry) (x : Entry) :=
  x ∈ es ∧ (x.secured = true → ∀ z ∈ es, z.secured = true)

theorem front_iff (es : List Entry) (x : Entry) :
    x ∈ front es ↔ Preferred es x := by
  unfold front Preferred
  split
  · next h =>
    obtain ⟨z,w,n⟩ := List.any_eq_true.mp h
    rw [List.mem_filter]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨a,fun yes => False.elim (by simp [yes] at b)⟩
    · intro a
      refine ⟨a.1,?_⟩
      cases u : x.secured
      · rfl
      · simp [a.2 u z w] at n
  · next h =>
    refine ⟨fun a => ⟨a,fun _ z w => ?_⟩,fun a => a.1⟩
    cases u : z.secured
    · exact False.elim (h (List.any_eq_true.mpr ⟨z,w,by simp [u]⟩))
    · rfl

theorem separation (es : List Entry) (a b : Entry) (ha : a ∈ es)
    (x : a.secured = false) (y : b.secured = true) :
    a ∈ front es ∧ b ∉ front es := by
  rw [front_iff,front_iff]
  exact ⟨⟨ha,by simp [x]⟩,fun h => Bool.noConfusion (x.symm.trans (h.2 y a ha))⟩

def date (a : Entry) := a.due.getD a.born
def earliest (es : List Entry) :=
  es.filter (fun a => es.all fun b => decide (date a ≤ date b))

theorem earliest_iff (es : List Entry) (x : Entry) :
    x ∈ earliest es ↔ x ∈ es ∧ ∀ z ∈ es, date x ≤ date z := by
  simp [earliest,List.mem_filter,List.all_eq_true]

theorem filtered_iff (es : List Entry) (x : Entry) :
    x ∈ earliest (front es) ↔
      Preferred es x ∧ ∀ z, Preferred es z → date x ≤ date z := by
  simp only [earliest_iff,front_iff]

theorem minimum (es : List Entry) (ne : es ≠ []) : ∃ a, a ∈ earliest es := by
  induction es with
  | nil => exact False.elim (ne rfl)
  | cons x xs ih =>
    by_cases empty : xs = []
    · subst xs; exact ⟨x,by simp [earliest_iff]⟩
    obtain ⟨y,h⟩ := ih empty
    obtain ⟨u,t⟩ := (earliest_iff _ _).mp h
    by_cases g : date x ≤ date y
    · refine ⟨x,(earliest_iff _ _).mpr ⟨List.mem_cons_self _ _,?_⟩⟩
      intro z m
      rcases List.mem_cons.mp m with rfl|a
      · exact Nat.le_refl _
      · exact Nat.le_trans g (t z a)
    · refine ⟨y,(earliest_iff _ _).mpr ⟨List.mem_cons_of_mem _ u,?_⟩⟩
      intro z m
      rcases List.mem_cons.mp m with rfl|a
      · omega
      · exact t z a

inductive Clock where | terms | births | mixed
  deriving Repr, DecidableEq
def clock (es : List Entry) :=
  if es.all (fun e => e.due.isSome) then Clock.terms
  else if es.all (fun e => e.due.isNone) then Clock.births else Clock.mixed

theorem terms_iff (es : List Entry) :
    clock es = .terms ↔ ∀ e ∈ es, ∃ d, e.due = some d := by
  have h (e : Entry) : e.due.isSome = true ↔ ∃ d, e.due = some d := by
    cases e.due <;> simp
  unfold clock
  split
  · next g => simp only [List.all_eq_true,h] at g; exact ⟨fun _ => g,fun _ => rfl⟩
  · next g =>
    simp only [List.all_eq_true,h] at g
    split <;> simp [g]

theorem births_iff (es : List Entry) (ne : es ≠ []) :
    clock es = .births ↔ ∀ e ∈ es, e.due = none := by
  have h (e : Entry) : e.due.isNone = true ↔ e.due = none := by cases e.due <;> simp
  unfold clock
  split
  · next g =>
    refine ⟨(fun z => by cases z),fun u => ?_⟩
    cases es with
    | nil => exact False.elim (ne rfl)
    | cons e es =>
      have v := List.all_eq_true.mp g e (List.mem_cons_self _ _)
      simp [u e (List.mem_cons_self _ _)] at v
  · simp only [List.all_eq_true,h]
    split <;> simp_all

def samePast (p : Payment) (es : List Entry) :=
  es.all fun a => a.due.isSome && decide (date a ≤ p.whenPaid.day) &&
    es.all (fun z => z.due == a.due)

theorem past_iff (p : Payment) (es : List Entry) (ne : es ≠ []) :
    samePast p es = true ↔ ∃ d, d ≤ p.whenPaid.day ∧ ∀ z ∈ es, z.due = some d := by
  unfold samePast
  simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · intro h
    cases es with
    | nil => exact False.elim (ne rfl)
    | cons a as =>
      obtain ⟨⟨u,v⟩,g⟩ := h a (List.mem_cons_self _ _)
      cases e : a.due with
      | none => simp [e] at u
      | some d => exact ⟨d,by simpa [date,e] using v,fun x m => (g x m).trans e⟩
  · rintro ⟨d,h,u⟩ a m
    exact ⟨⟨by simp [u a m],by simpa [date,u a m] using h⟩,
      fun z w => (u z w).trans (u a m).symm⟩

end Dogma.Destination
