import Dogma.OffsetMatureGuard

set_option autoImplicit false

namespace Dogma.Offset.Register.Audit.Catalog.Maturity

def requests (enough : Event → Bool) (xs : List Event) :=
  (xs.filter fun e => !enough e).map Item.uid

theorem requests_iff (k xs i) : i ∈ requests k xs ↔
    ∃ e ∈ xs, k e = false ∧ e.uid = i := by
  simp [requests, List.mem_map, List.mem_filter, and_assoc]



def screen (s : Source) (p : Policy) (v : Veto.Social) (es : List Event) (d : Moment)
    (enough : Event → Bool) : Except Fault Results :=
  let xs := through es d
  let errs := xs.filterMap (problems s)
  if !(clean s.entries) then .error .duplicateName
  else if !Trace.ordered xs then .error .order
  else if errs ≠ [] then .error (.paper errs)
  else if !xs.all enough then .error (.earlyData (requests enough xs))
  else match hearing s p v es d with
    | .ok rows => .ok rows
    | .error f => .error (.hearing f)

theorem original (s p v es d) :
    screen s p v es d (Catalog.sufficient s p) = Catalog.review s p v es d := rfl



def clarify (ids : List Key) (i : Key) (r : Detail.Report) :=
  if i ∈ ids then {r with obstacles := r.obstacles.filter (· != .passiveNotDue)} else r

theorem reasons_iff (ids i r reason) :
    reason ∈ (clarify ids i r).obstacles ↔
      reason ∈ r.obstacles ∧ (i ∈ ids → reason ≠ .passiveNotDue) := by
  by_cases h : i ∈ ids <;> simp [clarify, h, List.mem_filter]

def explain (ids : List Key) (ds : List Detail.Record) : List Detail.Record :=
  ds.map fun r => (r.1, r.2.map fun u => clarify ids r.1 u)

def display (ids : List Key) (rows : Results) : Results :=
  rows.map fun r => (r.1, r.2.map fun z => (z.1, explain ids z.2))

@[simp] theorem noOmission (rows) : display [] rows = rows := by
  simp [display, explain, clarify]

theorem displayed (ids rows x z ds) :
    (x, some (z, ds)) ∈ display ids rows ↔
      ∃ notes, (x, some (z, notes)) ∈ rows ∧ ds = explain ids notes := by
  constructor
  · rintro h
    obtain ⟨⟨y, v⟩, mem, eq⟩ := List.mem_map.mp h
    cases v with
    | none => simp at eq
    | some a =>
      rcases a with ⟨u, l⟩
      simp only [Option.map, Prod.mk.injEq, Option.some.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      exact ⟨l, mem, rfl⟩
  rintro ⟨l, mem, rfl⟩
  exact List.mem_map.mpr ⟨_, mem, rfl⟩

def omitted (s : Source) (p : Policy) (es : List Event) (d : Moment) :=
  requests (Catalog.sufficient s p) (through es d)



def review (s : Source) (p : Policy) (v : Veto.Social) (es : List Event) (d : Moment) :
    Except Fault Results :=
  (screen s p v es d (sufficient s p)).map (display (omitted s p es d))

def balances (s : Source) (p : Policy) (v : Veto.Social) (es : List Event) (d : Moment)
    (ns : List Name) : Except Fault (List Report) :=
  (review s p v es d).map fun rs =>
    rs.map fun r => (r.1, r.2.map fun z => (z.1.failure, ns.map (read s z.1 d)))

def Checked (s : Source) (es : List Event) (d : Moment) :=
  clean s.entries = true ∧ Trace.ordered (through es d) = true ∧
    (through es d).filterMap (problems s) = []

theorem accepted (s p v es d rows) :
    review s p v es d = .ok rows ↔
      Checked s es d ∧ (through es d).all (sufficient s p) = true ∧
      ∃ rs, hearing s p v es d = .ok rs ∧ rows = display (omitted s p es d) rs := by
  unfold review screen Checked
  dsimp only
  split
  · rename_i bad
    simp [Except.map, Bool.not_eq_true'] at bad ⊢
    simp [bad]
  split
  · rename_i bad
    simp at bad
    simp [Except.map, bad]
  split
  · rename_i bad
    simp [Except.map, bad]
  split
  · rename_i bad
    simp at bad
    simp [Except.map, bad]
  rename_i a b c k
  simp [-List.all_eq_true] at a b c k
  cases hearing s p v es d <;> simp [Except.map, a, b, c, k, -List.all_eq_true]
  exact eq_comm

theorem pending (s p v es d ids) (checked : Checked s es d) :
    review s p v es d = .error (.earlyData ids) ↔
      (through es d).all (sufficient s p) = false ∧
        ids = requests (sufficient s p) (through es d) := by
  obtain ⟨a, b, c⟩ := checked
  cases k : (through es d).all (sufficient s p) <;>
    cases h : hearing s p v es d <;>
      simp [review, screen, a, b, c, k, h, Except.map, eq_comm]

theorem full (s p v es d) (all : (through es d).all (Catalog.sufficient s p) = true) :
    review s p v es d = Catalog.review s p v es d := by
  have enough : (through es d).all (sufficient s p) = true :=
    List.all_eq_true.mpr fun e mem => by simp [sufficient, List.all_eq_true.mp all e mem]
  have none : omitted s p es d = [] := by
    cases eq : omitted s p es d with
    | nil => rfl
    | cons i rest =>
      have hit : i ∈ omitted s p es d := eq.symm ▸ List.mem_cons_self ..
      obtain ⟨e, mem, miss, _⟩ := (requests_iff ..).mp hit
      exact Bool.noConfusion (miss.symm.trans (List.all_eq_true.mp all e mem))
  have same : screen s p v es d (sufficient s p) = Catalog.review s p v es d := by
    rw [← original]
    simp only [screen, enough, all, Bool.not_true, Bool.false_eq_true, if_false]
  rw [review, same, none]
  cases Catalog.review s p v es d <;> simp [Except.map]


theorem preserved (s p v es d)
    (known : ∀ ids, Catalog.review s p v es d ≠ .error (.earlyData ids)) :
    review s p v es d = Catalog.review s p v es d := by
  by_cases all : (through es d).all (Catalog.sufficient s p) = true
  · exact full _ _ _ _ _ all
  by_cases ok : Checked s es d
  · obtain ⟨a, b, c⟩ := ok
    have old := known (omitted s p es d)
    rw [← original] at old
    simp [screen, omitted, a, b, c, all] at old
  rw [← original, review]
  simp only [Checked] at ok
  by_cases a : clean s.entries = true
  · by_cases b : Trace.ordered (through es d) = true
    · have c : (through es d).filterMap (problems s) ≠ [] := fun z => ok ⟨a, b, z⟩
      simp [screen, a, b, c, Except.map]
    simp [screen, a, b, Except.map]
  simp [screen, a, Except.map]

theorem sameBalances (s p v es d ns)
    (known : ∀ ids, Catalog.review s p v es d ≠ .error (.earlyData ids)) :
    balances s p v es d ns = Catalog.balances s p v es d ns := by
  rw [balances, preserved _ _ _ _ _ known]
  rfl



theorem postponed (s p v es d) (mode : p.law.view.early = .carryForward) :
    review s p v es d = Catalog.review s p v es d := by
  have same : sufficient s p = Catalog.sufficient s p := by
    funext e
    cases msg : e.what with
    | payment => simp [sufficient, bypass, msg]
    | delivery i who =>
      cases a : ((s.copies i).bind fun c => s.acts c.act) <;>
        simp [sufficient, bypass, msg, a, Option.any, unripe, mode]
  by_cases all : (through es d).all (Catalog.sufficient s p) = true
  · exact full _ _ _ _ _ all
  rw [review, same, original]
  cases h : Catalog.review s p v es d with
  | error _ => rfl
  | ok rs => exact False.elim (all (((Catalog.accepted ..).mp h).2.2.1.2))

end Dogma.Offset.Register.Audit.Catalog.Maturity
