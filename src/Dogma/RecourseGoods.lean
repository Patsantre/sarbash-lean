import Dogma.PluralPayout




set_option autoImplicit false

namespace Dogma.Plural.RecourseGoods
open External External.Schedule ShareBack.Contract
open External.Schedule.Expense (Request duty names unit othersDue together)
open BurdenSeveral.Portions (holders sumOf)



structure Standard where
  index : Key
  place : Key
  currency : Nat
  deriving Repr, DecidableEq

structure Quote where
  file : File
  atTime : Moment
  standard : Standard
  price : Nat
  confirmed : Evidence
  deriving Repr, DecidableEq





structure Review where
  r : Request
  cut : Moment
  fungible : Evidence
  quote : Option Quote := none
  deriving Repr, DecidableEq

def now (a : Review) := BurdenSeveral.termsAt a.r a.cut

inductive Terms where
  | general
  | special (text : Deed)
  | conflict
  deriving Repr, DecidableEq



def terms (a : Review) : Terms :=
  match Payout.firstText (now a) with
  | none => .general
  | some d => if Expense.sole (now a) d then .special d else .conflict

theorem general_iff (a) : terms a = .general ↔ ∀ d, ¬ Expense.Applies (now a) d := by
  rw [← Payout.noText]
  cases h : Payout.firstText (now a) with
  | none => simp [terms,h]
  | some d => cases e : Expense.sole (now a) d <;> simp [terms,h,e]

theorem special_iff (a d) : terms a = .special d ↔ Expense.Sole (now a) d := by
  constructor
  · intro h
    unfold terms at h
    split at h
    · contradiction
    split at h
    · rename_i e
      cases h
      exact (Expense.unique ..).mp e
    contradiction
  intro h
  simp [terms,Payout.selected h,(Expense.unique ..).mpr h]

theorem conflict_iff (a) : terms a = .conflict ↔
    (∃ d, Expense.Applies (now a) d) ∧ ∀ d, ¬ Expense.Sole (now a) d := by
  have absent : (∃ d, Expense.Applies (now a) d) ↔ ¬ (∀ d, ¬ Expense.Applies (now a) d) := by
    rw [← not_exists, Classical.not_not]
  rw [absent]
  simp only [← general_iff, ← special_iff]
  cases terms a <;> simp

def material : Object → Bool
  | .thing _ => true
  | _ => false

theorem material_iff (o) : material o = true ↔ ∃ k, o = .thing k := by
  cases o <;> simp [material]



def eligible (a : Review) :=
  let r := a.r
  decide (Payout.ledger r = some (Payout.filled r)) &&
    material (duty r).object && !Active.wholeThing (group r.x.c) &&
    a.fungible == .yes && r.expense == .yes && r.full == .yes &&
    r.x.asOf.through a.cut && decide (wires (now a).x = wires r.x) &&
    Trace.ordered r.internal && Payout.separateRows (now a) &&
    r.internal.all (fun e => !insideTransfer (duty r) r.x.asOf e) &&
    decide (terms a = .general)



structure Grounds (a : Review) : Prop where
  performance : Payout.Performance a.r
  goods : ∃ k, (duty a.r).object = .thing k
  divisible : Active.wholeThing (group a.r.x.c) = false
  uniform : a.fungible = .yes
  outlay : a.r.expense = .yes
  complete : a.r.full = .yes
  dates : a.r.x.asOf.through a.cut = true
  closed : wires (now a).x = wires a.r.x
  ordered : Trace.Admissible a.r.internal
  separate : Payout.Separate (now a)
  clean : ∀ e ∈ a.r.internal, insideTransfer (duty a.r) a.r.x.asOf e = false
  ordinary : ∀ d, ¬ Expense.Applies (now a) d

theorem eligible_iff (a) : eligible a = true ↔ Grounds a := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,Payout.performance_iff,
    material_iff,Bool.not_eq_true',beq_iff_eq,Trace.ordered_iff,Payout.separate_iff,
    List.all_eq_true,general_iff,and_assoc]
  exact ⟨fun ⟨p,g,d,u,e,f,t,w,o,s,c,b⟩ => ⟨p,g,d,u,e,f,t,w,o,s,c,b⟩,
    fun h => ⟨h.performance,h.goods,h.divisible,h.uniform,h.outlay,h.complete,h.dates,
      h.closed,h.ordered,h.separate,h.clean,h.ordinary⟩⟩



def portion (a : Review) (p : Person) :=
  if eligible a && decide (p ∈ othersDue a.r) then some (unit a.r) else none

theorem portion_iff (a p q) : portion a p = some q ↔
    Grounds a ∧ p ∈ names a.r ∧ p ≠ a.r.payer ∧
      q.total = (duty a.r).face ∧ q.count = (names a.r).length := by
  cases q
  simp [portion,ite_some_none_eq_some,eligible_iff,Expense.othersDue,List.mem_filter,
    Expense.unit,and_assoc]
  intros
  exact and_congr eq_comm eq_comm

theorem frame {a} (h : Grounds a) : Frame (duty a.r) :=
  ((JointDuty.determined_iff ..).mp h.performance.solidary).1

theorem deducted {a} (h : Grounds a) :
    Many.Distinct (othersDue a.r) ∧ (othersDue a.r).length + 1 = (names a.r).length ∧
    defaultPart (duty a.r) .payers a.r.payer = some (unit a.r) ∧
    portion a a.r.payer = none ∧
    (∀ p, portion a p = some (unit a.r) ↔ p ∈ names a.r ∧ p ≠ a.r.payer) ∧
    (unit a.r).total + (together a.r).total = (duty a.r).face * (unit a.r).count := by
  have d := (frame h).1
  have m := h.performance.payer
  have size (xs : List Person) (hd : Many.Distinct xs) :
      (xs.filter (· != a.r.payer)).length + (if a.r.payer ∈ xs then 1 else 0) = xs.length := by
    induction hd with
    | nil => simp
    | @cons p xs fresh _ ih =>
      by_cases e : a.r.payer = p
      · subst p
        simp [List.filter,fresh] at *
        omega
      simp [List.filter,e,(bne_iff_ne ..).mpr (Ne.symm e)] at *
      omega
  have n : (othersDue a.r).length + 1 = (names a.r).length := by
    simpa only [Expense.othersDue,if_pos m] using size (names a.r) d
  refine ⟨BurdenSeveral.distinctFilter d _,n,(Plural.default_iff ..).mpr ⟨frame h,m,rfl,rfl⟩,
    by simp [portion,Expense.othersDue,List.mem_filter],?_,?_⟩
  · intro p
    rw [portion_iff]
    exact ⟨fun g => ⟨g.2.1,g.2.2.1⟩, fun b => ⟨h,b.1,b.2,rfl,rfl⟩⟩
  change (duty a.r).face + (duty a.r).face * (othersDue a.r).length =
    (duty a.r).face * (names a.r).length
  rw [← n,Nat.mul_succ,Nat.add_comm]

theorem externalFacts {a} (h : Grounds a) :
    (∃ z, World a.r.x z) ∧ Expense.size a.r ≤ Payout.sent a.r ∧
    (∀ i j, about a.r.x.c i j = true → Schedule.balance a.r.x i j = some 0) ∧
    (∀ w ∈ wires a.r.x, w.what.object = (duty a.r).object ∧ 0 < w.what.units) ∧
    Payout.award a.r = none := by
  have e := (Payout.performance_iff _).mpr h.performance
  refine ⟨present _ h.performance.valid, (Payout.conservation_iff e).2.1,
    (Payout.discharged_iff e).mp rfl,?_,?_⟩
  · intro w m
    have q := (h.performance.valid.2.2.2.2.2.2 w m).2.2.1
    exact ⟨q.2.2.1.2.2.2.1.symm,q.2.2.2⟩
  cases u : Payout.award a.r with
  | none => rfl
  | some z =>
    obtain ⟨k,b⟩ := ((Payout.award_iff ..).mp u).1.money
    obtain ⟨_,g⟩ := h.goods
    rw [g] at b
    contradiction

theorem noOverride {a d} (s : Expense.Applies (now a) d) (p) : portion a p = none := by
  have b : ¬ Grounds a := fun h => h.ordinary d s
  simp [portion,eligible_iff,b]



theorem oneGiver {a b} (v : Grounds a) (u : Grounds b) (same : b.r.x = a.r.x) :
    a.r.payer = b.r.payer := by
  have ha := (Payout.performance_iff _).mpr v.performance
  have hb := (Payout.performance_iff _).mpr u.performance
  have s := ((Payout.ledger_iff ..).mp ha).1
  have nz : 0 < Expense.size a.r := Nat.mul_pos (frame v).2.2.2 s.valid.2.1
  have nzSum : sumOf (BurdenSeveral.Portions.due a.r) (Payout.rights a.r) ≠ 0 := by
    rw [s.total]; exact Nat.ne_of_gt nz
  obtain ⟨z,g⟩ := present _ s.valid
  apply Classical.byContradiction
  intro ne
  apply nzSum
  apply (Payout.zeroSum ..).mpr
  intro k m
  have km : k ∈ holders a.r := by
    unfold Payout.rights at m
    split at m
    · simp at m; exact m.symm ▸ s.holder
    exact m
  have ok : about a.r.x.c a.r.payer k = true := (Plural.endpoints ..).mpr ⟨s.payer,km⟩
  obtain ⟨n,t,pa⟩ := Payout.covers ((Payout.payment_iff _).mp ha) _ _ ok
  obtain ⟨l,y,pb⟩ := Payout.covers ((Payout.payment_iff _).mp hb) a.r.payer k
    (by rw [same]; exact ok)
  rw [same] at y pb
  obtain rfl := Option.some.inj (y.symm.trans t)
  obtain ⟨i,e,_,w⟩ := (Schedule.contribution ..).mp pa
  obtain ⟨j,f,_,q⟩ := (Schedule.contribution ..).mp pb
  have bound := Payout.twoPayers ne (picked z.chosen) l (entries a.r.x a.r.payer k)
  have wi := w z g
  have qj := q z g
  rw [Option.some.inj (e.symm.trans t)] at wi
  rw [Option.some.inj (f.symm.trans t)] at qj
  unfold Payout.own at wi qj
  rw [wi,qj] at bound
  rw [Option.some.inj ((s.amounts _ m).symm.trans t)]
  omega

end Dogma.Plural.RecourseGoods
