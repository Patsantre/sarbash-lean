import Dogma.TeamPriority






set_option autoImplicit false

namespace Dogma.Personal.Team.Book.Account.Priority.Notice

def prior (f : File) (t : Moment) (i : Person) : Bool :=
  f.steps.any fun e => directed f i e && e.time.earlier t

def Prior (f : File) (t : Moment) (i : Person) : Prop :=
  ∃ e ∈ f.steps, Delivered f i e ∧ e.time.earlier t=true

theorem prior_iff (f t i) : prior f t i=true ↔ Prior f t i := by
  simp only [prior, Prior, List.any_eq_true, Bool.and_eq_true, delivery]

theorem window (f t i) : prior f t i=true ↔
    ∃ e ∈ f.steps, e.deal=f.a.book.header.debt.deal ∧ e.what.on=f.a ∧
      e.what.sender=f.a.book.header.debt.creditor ∧ e.what.target=i ∧
      e.what.handed=true ∧ f.due.earlier e.time=true ∧ e.time.earlier t=true := by
  simp only [prior_iff, Prior, Delivered, and_assoc, and_left_comm, and_comm]

def cleared (f : File) (t : Moment) :=
  match f.a.rule with
  | .all => f.a.front.all (prior f t)
  | .any => f.a.front.any (prior f t)


def First (f : File) (t : Moment) : Prop :=
  match f.a.rule with
  | .all => ∀ i ∈ f.a.front, Prior f t i
  | .any => ∃ i ∈ f.a.front, Prior f t i

theorem cleared_iff (f t) : cleared f t=true ↔ First f t := by
  cases h : f.a.rule <;>
    simp only [cleared, First, h, List.all_eq_true, List.any_eq_true, prior_iff]

theorem sequence (f : File) (d : Letter) : First f d.time ↔ Sequence f d := by
  rw [← cleared_iff, ← sequence_iff]
  rfl



def groups (f : File) (t : Moment) : List (List Person) :=
  match f.a.rule with
  | .all => (f.a.front.filter fun i => !prior f t i).map fun i => [i]
  | .any => if cleared f t then [] else [f.a.front]

def Covers (gs : List (List Person)) (xs : List Person) : Prop :=
  ∀ g ∈ gs, ∃ i ∈ g, i ∈ xs



def Requirement (f : File) (t : Moment) (xs : List Person) : Prop :=
  match f.a.rule with
  | .all => ∀ i ∈ f.a.front, Prior f t i ∨ i ∈ xs
  | .any => ∃ i ∈ f.a.front, Prior f t i ∨ i ∈ xs

theorem groups_iff (f t xs) : Covers (groups f t) xs ↔ Requirement f t xs := by
  cases r : f.a.rule with
  | all =>
    simp only [Covers, groups, Requirement, r]
    constructor
    · intro h i hi
      by_cases a : prior f t i=true
      · exact .inl ((prior_iff ..).mp a)
      · have m : i ∈ f.a.front.filter (fun j => !prior f t j) := by
          have z := Bool.eq_false_iff.mpr a
          simp [List.mem_filter,hi,z]
        obtain ⟨j,hj,y⟩ := h [i] (List.mem_map.mpr ⟨i,m,rfl⟩)
        have ji : j=i := by simpa using hj
        exact .inr (ji ▸ y)
    · intro h g m
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
      have k := List.mem_filter.mp hi
      exact ⟨i,by simp,(h i k.1).resolve_left (by
        intro a
        simpa [(prior_iff ..).mpr a] using k.2)⟩
  | any =>
    have c : cleared f t=true ↔ ∃ i ∈ f.a.front, Prior f t i := by
      simp only [cleared_iff, First, r]
    by_cases y : cleared f t=true
    · obtain ⟨i,hi,p⟩ := c.mp y
      simp only [groups, Requirement, r, if_pos y]
      exact ⟨fun _ => ⟨i,hi,.inl p⟩, fun _ g h => by cases h⟩
    · have no := mt c.mpr y
      simp [groups, Requirement, r, y, Covers]
      constructor
      · rintro ⟨i,h,k⟩
        exact ⟨i,h,.inr k⟩
      · rintro ⟨i,h,k⟩
        exact ⟨i,h,k.resolve_left (fun p => no ⟨i,h,p⟩)⟩

theorem complete_iff (f t) : groups f t=[] ↔ First f t := by
  have e (gs) : gs=[] ↔ Covers gs [] := by
    constructor
    · rintro rfl g h
      cases h
    · intro h
      cases gs with
      | nil => rfl
      | cons g gs =>
        obtain ⟨i,_,m⟩ := h g (by simp)
        cases m
  rw [e, groups_iff]
  cases h : f.a.rule <;> simp [Requirement, First, h]


def Missed (f : File) (t : Moment) : Prop :=
  match f.a.rule with
  | .all => ∃ i ∈ f.a.front, ¬ Prior f t i
  | .any => ∀ i ∈ f.a.front, ¬ Prior f t i

theorem missed_iff (f t) : Missed f t ↔ ¬ First f t := by
  cases h : f.a.rule with
  | any => simp [Missed, First, h]
  | all =>
    simp only [Missed, First, h, ← prior_iff]
    constructor
    · rintro ⟨i,k,z⟩ g
      exact z (g i k)
    · intro no
      have m : (f.a.front.any fun i => !prior f t i)=true := by
        cases a : (f.a.front.any fun i => !prior f t i) with
        | true => rfl
        | false =>
          apply False.elim
          apply no
          intro i hi
          cases g : prior f t i with
          | true => rfl
          | false =>
            have yes : (f.a.front.any fun j => !prior f t j)=true := List.any_eq_true.mpr
              ⟨i,hi,by simp [g]⟩
            exact Bool.noConfusion (a.symm.trans yes)
      obtain ⟨i,k,z⟩ := List.any_eq_true.mp m
      exact ⟨i,k,fun y => by simp [y] at z⟩



def entries (f : File) (t : Moment) := f.steps.filter fun e => e.time.through t

def slot (f : File) (t : Moment) :=
  let xs := entries f t
  let ys := past f.bank t
  Trace.ordered xs && EventKeys.disjoint xs f.signs && EventKeys.disjoint xs ys &&
  xs.all (fun x => x.time.earlier t && ys.all (fun y => x.time != y.time)) &&
  ys.all (fun y => t != y.time)

def OpenSlot (f : File) (t : Moment) : Prop :=
  let xs := entries f t
  let ys := past f.bank t
  Trace.Admissible xs ∧ (∀ x ∈ xs, ∀ s ∈ f.signs, x.uid≠s.uid) ∧
  (∀ x ∈ xs, ∀ y ∈ ys, x.uid≠y.uid) ∧
  (∀ x ∈ xs, x.time.earlier t=true ∧ ∀ y ∈ ys, x.time≠y.time) ∧
  ∀ y ∈ ys, t≠y.time

theorem slot_iff (f t) : slot f t=true ↔ OpenSlot f t := by
  simp only [slot, OpenSlot, Bool.and_eq_true, Trace.ordered_iff, EventKeys.disjoint_iff,
    List.all_eq_true, bne_iff_ne, and_assoc]

def check (f : File) (t : Moment) :=
  valid f && Edition.choice f.a.book (f.signs.map extract) f.due none &&
    f.due.earlier t && slot f t

def Checked (f : File) (t : Moment) : Prop :=
  Agreed f ∧ Edition.Current f.a.book (f.signs.map extract) f.due none ∧
  f.due.earlier t=true ∧ OpenSlot f t

theorem check_iff (f t) : check f t=true ↔ Checked f t := by
  simp only [check, Checked, Bool.and_eq_true, valid_iff, Edition.criterion, slot_iff, and_assoc]

structure Duty where
  creditor : Person
  deal : Deal
  afterDue : Moment
  beforeLast : Moment
  front : List Person
  mode : Mode
  required : List (List Person)
  last : Person
  deriving Repr, DecidableEq



def plan (f : File) (t : Moment) : Option Duty :=
  if check f t then
    some ⟨f.a.book.header.debt.creditor, f.a.book.header.debt.deal,
      f.due, t, f.a.front, f.a.rule, groups f t, f.a.last⟩
  else none

theorem plan_iff (f t p) : plan f t=some p ↔
    Checked f t ∧ p=⟨f.a.book.header.debt.creditor, f.a.book.header.debt.deal,
      f.due, t, f.a.front, f.a.rule, groups f t, f.a.last⟩ := by
  unfold plan
  rw [← check_iff]
  split
  · rename_i h
    rw [Option.some.injEq, eq_comm, and_iff_right h]
  · rename_i h
    simp [h]



theorem duty_iff (f t who deal lo hi last xs) :
    (∃ p, plan f t=some p ∧ p.creditor=who ∧ p.deal=deal ∧ p.afterDue=lo ∧
      p.beforeLast=hi ∧ p.last=last ∧ Covers p.required xs) ↔
    Checked f t ∧ f.a.book.header.debt.creditor=who ∧ f.a.book.header.debt.deal=deal ∧
      f.due=lo ∧ t=hi ∧ f.a.last=last ∧ Requirement f t xs := by
  constructor
  · rintro ⟨p,h,k⟩
    obtain ⟨a,rfl⟩ := (plan_iff ..).mp h
    obtain ⟨w,d,l,u,z,g⟩ := k
    exact ⟨a,w,d,l,u,z,(groups_iff ..).mp g⟩
  · rintro ⟨a,rfl,rfl,rfl,rfl,rfl,h⟩
    exact ⟨_,(plan_iff ..).mpr ⟨a,rfl⟩,rfl,rfl,rfl,rfl,rfl,(groups_iff ..).mpr h⟩

end Dogma.Personal.Team.Book.Account.Priority.Notice
