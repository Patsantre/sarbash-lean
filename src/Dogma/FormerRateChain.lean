import Dogma.FormerRate

set_option autoImplicit false
namespace Dogma.Personal.Amend.FormerRate



def active (f : Loan) (xs : List Update) :=
  xs.filter fun x => decide (x.version.day ≤ f.cut)

theorem active_iff (f xs x) :
    x ∈ active f xs ↔ x ∈ xs ∧ x.version.day ≤ f.cut := by
  simp [active, List.mem_filter]

def keys (xs : List Update) := xs.map fun x => x.version.key

def walk (f : Loan) : Nat → Position → List Update → List Position
  | _, s, [] => [s]
  | n, s, x::xs =>
    if valid f n x then
      (vote f (endOf f xs) x).options.bind fun b =>
        walk f x.version.day (step f s x b) xs
    else []

def run (f : Loan) (xs : List Update) :=
  let ys := active f xs
  if Chain.initial f.file && EventKeys.distinct (f.first.key :: keys ys) then
    walk f f.first.day (start f) ys
  else []

structure Answer where
  position : Position
  payable : Nat
  deriving DecidableEq, Repr

def assess (f : Loan) (xs : List Update) : List Answer :=
  (run f xs).map fun s => ⟨s, s.payable f⟩


def ask (f : Loan) (xs : List Update) (test : Answer → Bool) :=
  Evidence.conclude (assess f xs) test

def Opening (f : Loan) :=
  f.link.loan ≠ f.link.security ∧ f.link.debtor ≠ f.link.creditor ∧
  f.link.debtor ≠ f.link.surety ∧ f.link.creditor ≠ f.link.surety ∧
  f.first.day ≤ f.cut ∧ f.first.day ≤ f.first.price.due ∧ 0 < f.first.price.principal

theorem opening_iff (f) : Chain.initial f.file = true ↔ Opening f := by
  simp [Chain.initial, Opening, Loan.file, Price.terms, positive, and_assoc]



inductive History (f : Loan) : Nat → Position → List Update → Position → Prop
  | done (n s) : History f n s [] s
  | more {n s x xs b z t} :
      Valid f n x → Choice f (endOf f xs) x b → Rule f s x b z →
      History f x.version.day z xs t → History f n s (x::xs) t

theorem walk_iff (f n s xs t) : t ∈ walk f n s xs ↔ History f n s xs t := by
  constructor
  · induction xs generalizing n s with
    | nil =>
      simp [walk]
      rintro rfl
      exact .done _ _
    | cons x xs ih =>
      rw [walk]
      split
      · next h =>
        intro m
        obtain ⟨b, p, r⟩ := Joint.collect.mp m
        exact .more ((valid_iff ..).mp h) ((vote_iff ..).mp p)
          ((step_iff ..).mp rfl) (ih _ _ r)
      simp
  intro a
  induction a with
  | done => exact List.mem_cons_self ..
  | @more n s x xs b z t h p r _ ih =>
    rw [walk, if_pos ((valid_iff ..).mpr h)]
    apply Joint.collect.mpr
    exact ⟨b, (vote_iff ..).mpr p, by rw [(step_iff ..).mpr r]; exact ih⟩

def Permitted (f : Loan) (xs : List Update) (t : Position) :=
  Opening f ∧ EventKeys.Unique (f.first.key :: keys (active f xs)) ∧
    History f f.first.day (start f) (active f xs) t

theorem run_iff (f xs t) : t ∈ run f xs ↔ Permitted f xs t := by
  simp only [run, Permitted, ← opening_iff, ← EventKeys.distinct_iff, ← walk_iff]
  cases Chain.initial f.file <;>
    cases EventKeys.distinct (f.first.key :: keys (active f xs)) <;> simp



def Result (f : Loan) (xs : List Update) (a : Answer) :=
  Permitted f xs a.position ∧ a.payable ≤ a.position.room ∧ a.payable ≤ 100*f.cap ∧
  (a.payable = a.position.room ∨ a.payable = 100*f.cap)

theorem assess_iff (f xs a) : a ∈ assess f xs ↔ Result f xs a := by
  cases a with
  | mk s m =>
    simp only [assess, List.mem_map, Answer.mk.injEq, run_iff, Result, Position.payable]
    constructor
    · rintro ⟨_, p, rfl, rfl⟩
      exact ⟨p, by omega⟩
    rintro ⟨p,u,v,w⟩
    exact ⟨_, p, rfl, by omega⟩

theorem ask_iff (f xs test b) :
    (ask f xs test).allows b = true ↔ ∃ a, Result f xs a ∧ test a = b := by
  simp only [ask, Evidence.conclude_iff, assess_iff]



def certain (f : Loan) (xs : List Update) : Option Answer :=
  match assess f xs with
  | [] => none
  | a::as => if as.all (fun y => y == a) then some a else none

theorem certain_iff (f xs a) : certain f xs = some a ↔
    Result f xs a ∧ ∀ y, Result f xs y → y = a := by
  simp only [← assess_iff, certain]
  cases assess f xs with
  | nil => simp
  | cons z zs =>
    simp only [List.all_eq_true, beq_iff_eq]
    constructor
    · split
      · next ok =>
        intro he
        have hz := Option.some.inj he
        subst a
        refine ⟨List.mem_cons_self .., ?_⟩
        intro y m
        exact (List.mem_cons.mp m).elim id (ok y)
      simp
    rintro ⟨_,u⟩
    have e := u z (List.mem_cons_self ..)
    subst a
    exact if_pos (fun y m => u y (List.mem_cons_of_mem _ m))


def Consistent (f : Loan) : Nat → List Update → Prop
  | _, [] => True
  | n, x::xs => Valid f n x ∧ (∃ b, Choice f (endOf f xs) x b) ∧
      Consistent f x.version.day xs

theorem exists_iff (f n s xs) : (∃ t, History f n s xs t) ↔ Consistent f n xs := by
  induction xs generalizing n s with
  | nil => exact ⟨fun _ => trivial, fun _ => ⟨_, .done _ _⟩⟩
  | cons x xs ih =>
    rw [Consistent]
    constructor
    · rintro ⟨t,h⟩
      cases h with
      | more a b _ r => exact ⟨a, ⟨_,b⟩, (ih _ _).mp ⟨_, r⟩⟩
    rintro ⟨a, ⟨b, p⟩, c⟩
    obtain ⟨t,h⟩ := (ih _ (step f s x b)).mpr c
    exact ⟨t, .more a p ((step_iff ..).mp rfl) h⟩

def current : Edition → List Update → Edition
  | a, [] => a
  | _, x::xs => current x.version xs

theorem debtor (f n s xs t) (h : History f n s xs t) :
    t.debt = current s.debt xs := by
  induction h with
  | done => rfl
  | more _ _ r _ ih => rw [current, ← r.1]; exact ih

theorem parties (f xs) :
    (∃ a ∈ assess f xs, a.position.debt = current f.first (active f xs)) ↔
    Opening f ∧ EventKeys.Unique (f.first.key :: keys (active f xs)) ∧
      Consistent f f.first.day (active f xs) := by
  constructor
  · rintro ⟨a,m,_⟩
    obtain ⟨⟨i,k,h⟩,_⟩ := (assess_iff ..).mp m
    exact ⟨i,k,(exists_iff ..).mp ⟨_,h⟩⟩
  rintro ⟨i,k,v⟩
  obtain ⟨s,h⟩ := (exists_iff f _ (start f) _).mpr v
  exact ⟨⟨s,s.payable f⟩, List.mem_map.mpr ⟨s,(run_iff ..).mpr ⟨i,k,h⟩,rfl⟩,
    debtor _ _ _ _ _ h⟩

def Within (s : Position) :=
  s.room ≤ s.debt.price.total ∧ s.room ≤ s.basis.price.total

theorem inside (f s x b z) (prior : Within s) (h : Rule f s x b z) : Within z := by
  unfold Within
  rw [h.1]
  rcases h.2 with ⟨_,q,m⟩ | ⟨_,_,_,q,m⟩
  · simp [q,m]
  rw [q,m]
  exact ⟨Nat.min_le_right ..,Nat.le_trans (Nat.min_le_left ..) prior.2⟩

theorem limits (f xs a) (h : a ∈ assess f xs) :
    a.position.debt = current f.first (active f xs) ∧
    a.payable ≤ a.position.debt.price.total ∧ a.payable ≤ a.position.basis.price.total ∧
    a.payable ≤ 100*f.cap := by
  obtain ⟨⟨_,_,u⟩,r,c,_⟩ := (assess_iff ..).mp h
  have w (n s ys t) (l : History f n s ys t) (p : Within s) : Within t := by
    induction l with
    | done => exact p
    | more _ _ law _ ih => exact ih (inside _ _ _ _ _ p law)
  have e := w _ _ _ _ u ⟨Nat.le_refl _, Nat.le_refl _⟩
  exact ⟨debtor _ _ _ _ _ u, Nat.le_trans r e.1, Nat.le_trans r e.2, c⟩

theorem future (f : Loan) (xs : List Update) (x : Update) (later : f.cut < x.version.day) :
    assess f (xs ++ [x]) = assess f xs := by
  have e : active f (xs ++ [x]) = active f xs := by
    induction xs with
    | nil => simp [active, Nat.not_le_of_gt later]
    | cons a xs ih =>
      unfold active at *
      change (a :: (xs ++ [x])).filter _ = _
      simp only [List.filter, ih]
  simp only [assess, run, e]

end Dogma.Personal.Amend.FormerRate
