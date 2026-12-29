import Dogma.Selection


set_option autoImplicit false
namespace Dogma.Destination

def NoException (d : ExceptionFacts) := d.statute = .no ∧ d.contract = .no

def DefaultChoice (r : Rule) (p : Payment) (es : List Entry) (d : Departures)
    (a : Cause) (ys : List Entry) : Prop :=
  match r.path with
  | .timeOnly => NoException d.third ∧ DateResult r p es.length es a ys
  | .securityOnly => NoException d.second ∧
      (∃ e ∈ es, e.secured = true) ∧ ¬(∀ e ∈ es, e.secured = true) ∧
      (front es).length = 1 ∧ a = .unsecured ∧ ys = front es
  | .context => NoException d.second ∧
      (((front es).length = 1 ∧ a = .unsecured ∧ ys = front es) ∨
      ((front es).length ≠ 1 ∧ NoException d.third ∧
        DateResult r p es.length (front es) a ys))

theorem default_iff (r : Rule) (p : Payment) (es : List Entry) (d : Departures)
    (a : Cause) (ys : List Entry) :
    fallback r p es d = .target a ys ↔ DefaultChoice r p es d a ys := by
  cases u : r.path with
  | context => rw [context_iff _ _ _ _ _ _ u]; simp [DefaultChoice,u,NoException,and_assoc]
  | timeOnly => simp [DefaultChoice,fallback,u,stage_iff,byDate_iff,NoException,and_assoc]
  | securityOnly =>
    simp only [DefaultChoice,fallback,u,stage_iff,NoException,← List.any_eq_true,
      ← List.all_eq_true]
    cases es.any Entry.secured <;> cases es.all Entry.secured <;>
      by_cases e : (front es).length = 1 <;> simp [e,and_assoc] <;> simp only [eq_comm] <;> simp

def Inoperative (v : View) (p : Payment) (es : List Entry) (m : Message) :=
  (∃ k, Possible m k) ∧ ∀ k, Possible m k → ¬Manifest v p es m k

theorem no_iff (v : View) (p : Payment) (es : List Entry) (m : Message) :
    implied v p es m = .no ↔ Inoperative v p es m := by
  have aux {α : Type} (xs : List α) (f : α → Bool) :
      Evidence.conclude xs f = .no ↔ Evidence.conclude xs (fun k => !f k) = .yes := by
    simp only [Evidence.conclude,Bool.not_not]
    cases xs.any f <;> cases xs.any (fun x => !f x) <;> decide
  simp only [implied,aux,Evidence.certain_iff,Inoperative,completions_iff,← chosen_iff,
    Bool.not_eq_true,Bool.not_eq_true']

def PrimaryChoice (r : Rule) (p : Payment) (es : List Entry) (s : Signal)
    (d : Departures) (a : Cause) (ys : List Entry) :=
  match s with
  | .absent => DefaultChoice r p es d a ys
  | .only m =>
      (((∃ k, Possible m k) ∧ ∀ k, Possible m k → Manifest r.view p es m k) ∧
        a = Cause.appointed ∧ ys = directGroup es m.forKey) ∨
      (Inoperative r.view p es m ∧ DefaultChoice r p es d a ys)
  | _ => False

theorem primary_iff (r : Rule) (p : Payment) (es : List Entry) (s : Signal)
    (d : Departures) (a : Cause) (ys : List Entry) :
    assignment r p es s d = .target a ys ↔ PrimaryChoice r p es s d a ys := by
  cases s with
  | only m =>
    simp only [assignment,nominate,PrimaryChoice,← default_iff,← no_iff,← binding_iff]
    cases implied r.view p es m <;> simp [eq_comm]
  | _ => simp [assignment,PrimaryChoice,default_iff]

def Chooses (r : Rule) (p : Payment) (es : List Entry) (s : Signal) (d : Departures)
    (a : Cause) (ys : List Entry) :=
  Histories s d ∧ Pool p es ∧ 0 < p.units ∧ p.units < principal es ∧
  let isolated := r.isolatedTie = true ∧
    ∃ day, day ≤ p.whenPaid.day ∧ ∀ e ∈ es, e.due = some day
  ((isolated ∧ NoException d.third ∧ a = .isolatedTie ∧ ys = es) ∨
    (¬isolated ∧ PrimaryChoice r p es s d a ys))

theorem select_iff (r : Rule) (p : Payment) (es : List Entry) (s : Signal)
    (d : Departures) (a : Cause) (ys : List Entry) :
    select r p es s d = .target a ys ↔ Chooses r p es s d a ys := by
  rw [validChoice]
  unfold priority Chooses
  apply and_congr_right
  intro _
  dsimp only
  split
  · next h =>
    obtain ⟨pool,u,v⟩ := (applies_iff _ _).mp h
    have ne : es ≠ [] := by
      intro e
      rw [e,principal] at v
      omega
    simp only [pool,u,v,true_and,← past_iff _ es ne,← Bool.and_eq_true]
    split
    · next t => rw [stage_iff]; simp [t,NoException,and_assoc] <;> simp only [eq_comm] <;> simp
    · next t => simp [t,primary_iff]
  · next h =>
    rw [applies_iff] at h
    exact ⟨(fun g => by cases g),fun z => False.elim (h ⟨z.1,z.2.1,z.2.2.1⟩)⟩

theorem excludes (r : Rule) (p : Payment) (es : List Entry) (s : Signal)
    (d : Departures) (why : Problem)
    (h : select r p es s d = .stop why) : ¬∃ a ys, Chooses r p es s d a ys := by
  rintro ⟨a,ys,v⟩
  have w := (select_iff _ _ _ _ _ _ _).mpr v
  rw [h] at w
  cases w
end Dogma.Destination
