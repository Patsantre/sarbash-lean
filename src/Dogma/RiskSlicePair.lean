import Dogma.RiskSliceCapacity
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

namespace Dogma.RiskSlice
open Cession Offset Offset.Triangle Offset.Triangle.ByAssignment
open Offset.Triangle.ByAssignment.Current Offset.Triangle.ByAssignment.Current.Papers
open Offset.LocalKey



structure Other where
  claim : Claim
  basis : Moment
  arose : Moment
  available : Evidence
  bars : Window.FileBars
  deriving Repr

structure History where
  first : Docket

  extra : Option Other := none
  deriving Repr

def second (h : History) : Docket :=
  match h.extra with
  | none => h.first
  | some y => {h.first with
      f := {h.first.f with counter := y.claim, basis := y.basis, arose := y.arose, available := y.available}
      bars := y.bars}

def label (x : Docket) : Context.Ref := (x.f.counter.b.deal,x.f.counter.b.key)

def separateRights (h : History) := h.extra.isSome → label h.first ≠ label (second h)

instance (h : History) : Decidable (separateRights h) := by unfold separateRights; infer_instance

theorem common (h : History) :
    title (second h) = title h.first ∧ (second h).instant = h.first.instant ∧
    (second h).f.mail = h.first.f.mail ∧ (second h).f.price = h.first.f.price ∧
    (second h).view = h.first.view := by
  unfold second
  cases h.extra <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem uniqueSubject {h : History} (ids : separateRights h) (two : h.extra.isSome = true)
    {a : Accepted} (first : normalize a = named h.first.f) :
    normalize a ≠ named (second h).f := by
  intro k
  obtain ⟨_,_,deal,key,_⟩ := specified _ _ (first.symm.trans k)
  exact ids two (Prod.ext deal key)

def pool (h : History) (s : Share) :=
  if h.extra.isSome then s.acquired.b.units else min s.acquired.b.units h.first.f.counter.b.units


def Trial (x : Docket) (s : Share) (n i : Nat) :=
  n = 0 ∨ ∃ q z, Local.AcceptedAct x q s z ∧ q.n.uid = i ∧ z.net = n

def Joint (h : History) (s : Share) (m n : Nat) :=
  (∃ i j, i ≠ j ∧ Trial h.first s m i ∧ Trial (second h) s n j) ∧
  m + n ≤ s.acquired.b.units ∧
  (h.extra = none → m + n ≤ h.first.f.counter.b.units)

structure Limits where
  a : Nat
  b : Nat
  total : Nat
  deriving Repr, DecidableEq

def limits (h : History) (s : Share) : Limits :=
  ⟨capacity h.first s,capacity (second h) s,pool h s⟩

def Feasible (l : Limits) (m n : Nat) := m ≤ l.a ∧ n ≤ l.b ∧ m + n ≤ l.total

theorem trial_iff {x s} (t : title x = .ok s) (n i : Nat) (hi : Verified.unused x.f ≤ i) :
    Trial x s n i ↔ n ≤ capacity x s := by
  constructor
  · rintro (rfl | ⟨q,z,a,_,rfl⟩)
    · exact Nat.zero_le _
    exact (capacity_iff t _).mpr (.inr ⟨q,s,z,a,rfl⟩)
  · intro k
    by_cases zero : n = 0
    · exact .inl zero
    obtain ⟨q,z,a,uid,_,net⟩ := room t i hi (by omega) k
    exact .inr ⟨q,z,a,uid,net⟩

theorem joint_iff {h : History} {s} (t : title h.first = .ok s) (m n : Nat) :
    Feasible (limits h s) m n ↔ Joint h s m n := by
  have u := (common h).1.trans t
  have p : m+n ≤ pool h s ↔ m+n ≤ s.acquired.b.units ∧
      (h.extra = none → m+n ≤ h.first.f.counter.b.units) := by
    cases g : h.extra <;> simp [pool,g,Nat.le_min]
  simp only [Feasible,limits,p,Joint]
  constructor
  · rintro ⟨a,b,k⟩
    let i := max (Verified.unused h.first.f) (Verified.unused (second h).f)
    exact ⟨⟨i,i+1,Nat.ne_of_lt (Nat.lt_succ_self i),
      (trial_iff t m i (Nat.le_max_left ..)).mpr a,
      (trial_iff u n (i+1) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_succ i))).mpr b⟩,k⟩
  · rintro ⟨⟨i,j,_,a,b⟩,k⟩
    have small {x s n id} (ts : title x = .ok s) (p : Trial x s n id) : n ≤ capacity x s := by
      rw [capacity_iff ts]
      rcases p with zero|⟨q,z,c,_,w⟩
      · exact .inl zero
      exact .inr ⟨q,s,z,c,w⟩
    exact ⟨small t a,small u b,k⟩




inductive Reading where
  | general | byTitle | statedOnly
  deriving Repr, DecidableEq

structure Pact where
  subject : Accepted


  limit : Option Nat
  aware : Evidence
  agreed : Evidence
  lawful : Evidence
  deriving Repr

structure Facts where
  aware : Bool
  agreed : Bool
  lawful : Bool
  deriving Repr, DecidableEq

def Compatible (p : Pact) (b : Facts) :=
  p.aware.allows b.aware = true ∧ p.agreed.allows b.agreed = true ∧
    p.lawful.allows b.lawful = true

def worlds (p : Pact) : List Facts :=
  p.aware.options.bind fun k => p.agreed.options.bind fun a =>
    p.lawful.options.map fun l => ⟨k,a,l⟩

theorem member {α β : Type} (xs : List α) (f : α → List β) (v : β) :
    v ∈ xs.bind f ↔ ∃ x ∈ xs, v ∈ f x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change v ∈ f x ++ xs.bind f ↔ _
    simp [Joint.append,ih,or_and_right,exists_or]

theorem worlds_iff (p b) : b ∈ worlds p ↔ Compatible p b := by
  cases b
  simp [worlds,Compatible,member,List.mem_map,Evidence.option_iff,and_assoc]
  exact ⟨fun ⟨_,k,_,a,_,l,rfl,rfl,rfl⟩ => ⟨k,a,l⟩,
    fun ⟨k,a,l⟩ => ⟨_,k,_,a,_,l,rfl,rfl,rfl⟩⟩

def assents (b : Facts) := b.aware && b.agreed && b.lawful

def allowance (r : Reading) (p : Pact) (b : Facts) (x : Docket) (whole : Nat) :=
  if assents b && decide (normalize p.subject = named x.f) then
    match r with
    | .general => 0
    | .byTitle => p.limit.getD whole
    | .statedOnly => p.limit.getD 0
  else 0

theorem covers_iff (r p b x whole n) (hn : 0 < n) :
    n ≤ allowance r p b x whole ↔
      b.aware = true ∧ b.agreed = true ∧ b.lawful = true ∧ normalize p.subject = named x.f ∧
      r ≠ .general ∧ ((∃ k, p.limit = some k ∧ n ≤ k) ∨
        (p.limit = none ∧ r = .byTitle ∧ n ≤ whole)) := by
  by_cases a : assents b && decide (normalize p.subject = named x.f)
  · rw [allowance,if_pos a]
    simp only [assents,Bool.and_eq_true,decide_eq_true_eq] at a
    obtain ⟨⟨⟨k,g⟩,l⟩,e⟩ := a
    cases r <;> cases h : p.limit <;> simp [k,g,l,e,h,Nat.not_le_of_lt hn]
  · rw [allowance,if_neg a]
    simp only [assents,Bool.and_eq_true,decide_eq_true_eq] at a
    exact ⟨fun h => False.elim (Nat.not_le_of_lt hn h),
      fun ⟨k,g,l,e,_⟩ => False.elim (a ⟨⟨⟨k,g⟩,l⟩,e⟩)⟩


theorem legacy {x : Docket} {s} (t : title x = .ok s) (p : Pact) (b : Facts)
    (noCap : p.limit = none) :
    0 < capacity x s - allowance .byTitle p b x s.acquired.b.units ↔
    Local.risk x .accepted [p.subject] (assents b) = .ok (.ok (.ok .yes)) := by
  have le : capacity x s ≤ s.acquired.b.units := by
    unfold capacity
    split
    · exact ((bound_iff x s _).mp (Nat.le_refl _)).1
    · exact Nat.zero_le _
  rw [Local.risk_iff,← positive_iff t]
  simp only [Retained,List.mem_cons,List.not_mem_nil,or_false,exists_eq_left,allowance,Bool.and_eq_true,
    decide_eq_true_eq,noCap,Option.getD]
  split <;> rename_i g <;> simp [g] <;> omega

structure Cover where
  one : Nat
  two : Nat
  shared : Bool
  deriving Repr, DecidableEq

def cover (h : History) (s : Share) (r : Reading) (p : Pact) (b : Facts) : Cover :=
  ⟨allowance r p b h.first s.acquired.b.units,
   allowance r p b (second h) s.acquired.b.units,h.extra.isNone⟩


def burden (c : Cover) (m n : Nat) :=
  if c.shared then (m + n) - c.one else (m - c.one) + (n - c.two)

def taken (c : Cover) (m n : Nat) := m + n - burden c m n

theorem shares (c m n) :
    let a := min m c.one
    let b := min n (if c.shared then c.one - a else c.two)
    taken c m n = a + b ∧ burden c m n + taken c m n = m + n ∧
    (c.shared = true → taken c m n ≤ c.one) := by
  simp only [taken,burden]
  cases c.shared <;> simp <;> omega

def leftFirst (l : Limits) := (min l.a l.total,min l.b (l.total - l.a))
def rightFirst (l : Limits) := (min l.a (l.total - l.b),min l.b l.total)
def worst (l : Limits) (c : Cover) :=
  max (burden c (leftFirst l).1 (leftFirst l).2) (burden c (rightFirst l).1 (rightFirst l).2)

theorem extremes (l : Limits) :
    Feasible l (leftFirst l).1 (leftFirst l).2 ∧ Feasible l (rightFirst l).1 (rightFirst l).2 ∧
    (leftFirst l).1 + (leftFirst l).2 = min l.total (l.a + l.b) ∧
    (rightFirst l).1 + (rightFirst l).2 = min l.total (l.a + l.b) := by
  simp only [Feasible,leftFirst,rightFirst]
  omega

theorem bounded (l c m n) (ok : Feasible l m n) : burden c m n ≤ worst l c := by
  obtain ⟨a,b,k⟩ := ok
  obtain ⟨_,_,e,f⟩ := extremes l
  have top : m+n ≤ min l.total (l.a+l.b) := by omega
  have first : m ≤ (leftFirst l).1 := by simp only [leftFirst]; omega
  have last : n ≤ (rightFirst l).2 := by simp only [rightFirst]; omega
  simp only [worst,burden]
  cases c.shared <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega



theorem maximum_iff {h : History} {s} (t : title h.first = .ok s) (c : Cover) (z : Nat) :
    worst (limits h s) c = z ↔
    (∃ m n, Joint h s m n ∧ burden c m n = z) ∧
      ∀ m n, Joint h s m n → burden c m n ≤ z := by
  let l := limits h s
  have att : ∃ m n, Joint h s m n ∧ burden c m n = worst l c := by
    obtain ⟨a,b,_⟩ := extremes l
    unfold worst
    cases Nat.le_total (burden c (leftFirst l).1 (leftFirst l).2)
        (burden c (rightFirst l).1 (rightFirst l).2) with
    | inl p => exact ⟨_,_,(joint_iff t ..).mp b,(Nat.max_eq_right p).symm⟩
    | inr p => exact ⟨_,_,(joint_iff t ..).mp a,(Nat.max_eq_left p).symm⟩
  constructor
  · rintro rfl
    exact ⟨att, fun m n ok => bounded _ _ _ _ ((joint_iff t ..).mpr ok)⟩
  · rintro ⟨⟨m,n,ok,rfl⟩,u⟩
    obtain ⟨i,j,f,e⟩ := att
    exact Nat.le_antisymm (e ▸ u i j f : worst l c ≤ _) (bounded _ _ _ _ ((joint_iff t ..).mpr ok))

def gross (l : Limits) := min l.total (l.a + l.b)



def assumed (l : Limits) (c : Cover) :=
  if c.shared then min (gross l) c.one
  else min l.total (min l.a c.one + min l.b c.two)

def Peak (h : History) (s : Share) (f : Nat → Nat → Nat) (z : Nat) :=
  (∃ m n, Joint h s m n ∧ f m n = z) ∧ ∀ m n, Joint h s m n → f m n ≤ z

theorem peakUnique {h s f a b} (p : Peak h s f a) (q : Peak h s f b) : a = b := by
  obtain ⟨⟨i,j,v,rfl⟩,g⟩ := p
  obtain ⟨⟨m,n,k,rfl⟩,l⟩ := q
  exact Nat.le_antisymm (l i j v) (g m n k)

theorem gross_iff {h : History} {s} (t : title h.first = .ok s) (z : Nat) :
    gross (limits h s) = z ↔ Peak h s (fun x y => x+y) z := by
  have main : Peak h s (fun x y => x+y) (gross (limits h s)) := by
    obtain ⟨a,_,k,_⟩ := extremes (limits h s)
    refine ⟨⟨_,_,(joint_iff t ..).mp a,k⟩,?_⟩
    intro i j f
    obtain ⟨u,v,w⟩ := (joint_iff t ..).mpr f
    exact Nat.le_min.mpr ⟨w,Nat.add_le_add u v⟩
  exact ⟨fun e => e ▸ main,peakUnique main⟩

theorem mostTaken (l : Limits) (c : Cover) :
    (∃ m n, Feasible l m n ∧ taken c m n = assumed l c) ∧
    ∀ m n, Feasible l m n → taken c m n ≤ assumed l c := by
  constructor
  · cases e : c.shared
    · let w : Limits := ⟨min l.a c.one,min l.b c.two,l.total⟩
      obtain ⟨⟨a,b,d⟩,_,v,_⟩ := extremes w
      refine ⟨(leftFirst w).1,(leftFirst w).2,?_,?_⟩
      · exact ⟨Nat.le_trans a (Nat.min_le_left ..),Nat.le_trans b (Nat.min_le_left ..),d⟩
      · have ca : (leftFirst w).1 ≤ c.one := Nat.le_trans a (Nat.min_le_right ..)
        have cb : (leftFirst w).2 ≤ c.two := Nat.le_trans b (Nat.min_le_right ..)
        rw [(shares ..).1]
        simp only [e,Bool.false_eq_true,if_false,Nat.min_eq_left ca,Nat.min_eq_left cb,assumed]
        exact v
    · obtain ⟨a,_,v,_⟩ := extremes l
      refine ⟨_,_,a,?_⟩
      simp only [assumed,e,if_true,taken,burden,gross]
      omega
  · intro m n h
    obtain ⟨a,b,d⟩ := h
    obtain ⟨eq,cons,cap⟩ := shares c m n
    cases e : c.shared
    · rw [eq]
      simp only [e,assumed,Bool.false_eq_true,if_false]
      omega
    · simp only [e,assumed,gross,if_true]
      exact Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨by omega,by omega⟩,cap e⟩

theorem assumed_iff {h : History} {s} (t : title h.first = .ok s) (c z) :
    assumed (limits h s) c = z ↔ Peak h s (taken c) z := by
  have main : Peak h s (taken c) (assumed (limits h s) c) := by
    unfold Peak
    simp only [←joint_iff t]
    exact mostTaken _ _
  exact ⟨fun e => e ▸ main,peakUnique main⟩

end Dogma.RiskSlice
