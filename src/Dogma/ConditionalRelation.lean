import Dogma.ConditionalRelationTime
import Dogma.Outstanding





set_option autoImplicit false
namespace Dogma.Conditions.Relation

structure Document where
  one : Bond
  two : Bond
  opening : List Bond
  revised : Nat
  deriving Repr, DecidableEq

def localBook (x : Document) (d : Deal) := x.opening.filter (fun b => b.deal == d)

def pair (b c : Bond) :=
  monetary b && monetary c && b.source == c.source && b.key != c.key &&
    ((b.debtor == c.debtor && b.creditor == c.creditor) ||
     (b.debtor == c.creditor && b.creditor == c.debtor))

def Pair (b c : Bond) :=
  monetary b = true ∧ monetary c = true ∧ b.source = c.source ∧ b.key ≠ c.key ∧
    ((b.debtor = c.debtor ∧ b.creditor = c.creditor) ∨
     (b.debtor = c.creditor ∧ b.creditor = c.debtor))

theorem pair_iff (b c) : pair b c = true ↔ Pair b c := by
  simp [pair, Pair, and_assoc]



def addressed (b : Bond) : Incident → Bool
  | .invoice who toParty k => who == b.creditor && toParty == b.debtor && k == b.key
  | .vote p _ | .win p _ => p == b.debtor || p == b.creditor
  | .external _ => true

def Addressed (b : Bond) : Incident → Prop
  | .invoice who toParty k => who = b.creditor ∧ toParty = b.debtor ∧ k = b.key
  | .vote p _ | .win p _ => p = b.debtor ∨ p = b.creditor
  | .external _ => True

theorem addressed_iff (b i) : addressed b i = true ↔ Addressed b i := by
  cases i <;> simp [addressed, Addressed, and_assoc]

def inventory (x : Document) (a : Term) :=
  let bs := localBook x a.deal
  if a.changed == .create then bs == [x.two]
  else bs == [x.one,x.two] || bs == [x.two,x.one]

def Listed (x : Document) (a : Term) :=
  if a.changed = .create then localBook x a.deal = [x.two]
  else localBook x a.deal = [x.one,x.two] ∨ localBook x a.deal = [x.two,x.one]

theorem inventory_iff (x a) : inventory x a = true ↔ Listed x a := by
  by_cases h : a.changed = .create <;> simp [inventory, Listed, h]



def valid (x : Document) (a : Term) :=
  pair x.one x.two && x.one.deal == a.deal && x.two.deal == a.deal &&
  addressed x.one a.content && inventory x a && a.changed != .duty &&
  (a.changed != .alter || (decide (0 < x.revised) && x.revised != x.one.units))

def Valid (x : Document) (a : Term) :=
  Pair x.one x.two ∧ x.one.deal = a.deal ∧ x.two.deal = a.deal ∧
  Addressed x.one a.content ∧ Listed x a ∧ a.changed ≠ .duty ∧
  (a.changed = .alter → 0 < x.revised ∧ x.revised ≠ x.one.units)

theorem valid_iff (x a) : valid x a = true ↔ Valid x a := by
  by_cases h : a.changed = .alter <;>
    simp [valid, Valid, h, pair_iff, inventory_iff, addressed_iff, and_assoc]

def Ready (v : Source) (x : Document) (a : Term) (w : Watch) :=
  Valid x a ∧ Window.Covered v a ∧ Reliable a w

structure Report where
  cause : Option Cause
  one : Option Bond
  two : Option Bond
  available : Option Demand
  deriving Repr, DecidableEq



def Report.continues (r : Report) := r.one.isSome || r.two.isSome

def Report.book (r : Report) (x : Document) (d : Deal) :=
  r.one.toList ++ r.two.toList ++ x.opening.filter (fun b => b.deal != d)

def original (x : Document) (c : Change) : Report :=
  ⟨none, if c == .create then none else some x.one, some x.two, none⟩

def applyCause (x : Document) (c : Change) (z : Cause) : Report :=
  let left := if c == .endRight || c == .endDeal then none
              else some (if c == .alter then {x.one with units := x.revised} else x.one)
  ⟨some z, left, if c == .endDeal then none else some x.two,
     if c == .use then some x.one.answer else none⟩



def run (v : Source) (x : Document) (a : Term) (w : Watch) : Option Report :=
  if valid x a && Window.allowed v a && checked a w then
    some (match trigger a w with
      | none => original x a.changed
      | some z => applyCause x a.changed z)
  else none

def Initial (x : Document) (c : Change) (r : Report) :=
  (c = .create ∧ r = ⟨none,none,some x.two,none⟩) ∨
  (c ≠ .create ∧ r = ⟨none,some x.one,some x.two,none⟩)

def Effect (x : Document) (c : Change) (z : Cause) (r : Report) : Prop :=
  match c with
  | .create => r = ⟨some z,some x.one,some x.two,none⟩
  | .use => r = ⟨some z,some x.one,some x.two,some x.one.answer⟩
  | .alter => r = ⟨some z,some {x.one with units := x.revised},some x.two,none⟩
  | .endRight => r = ⟨some z,none,some x.two,none⟩
  | .endDeal => r = ⟨some z,none,none,none⟩
  | .duty => False

def Answer (v : Source) (x : Document) (a : Term) (w : Watch) (r : Report) :=
  Ready v x a w ∧
  (((¬ ∃ z, Grounded a w z) ∧ Initial x a.changed r) ∨
    ∃ z, Grounded a w z ∧ Effect x a.changed z r)

theorem gate_iff (v x a w) :
    (valid x a && Window.allowed v a && checked a w) = true ↔ Ready v x a w := by
  simp [Ready, valid_iff, Window.allowed, Window.Covered, catalogue, checked_iff, and_assoc]

theorem run_iff (v x a w r) : run v x a w = some r ↔ Answer v x a w r := by
  unfold run Answer
  split
  · rename_i h0
    have h := (gate_iff ..).mp h0
    have ne := h.1.2.2.2.2.2.1
    simp only [h, true_and, ←pending_iff _ _ h.2.2, ←trigger_iff a w _ h.2.2]
    cases trigger a w <;> cases hc : a.changed <;>
      simp [Initial, Effect, original, applyCause] <;> first | exact eq_comm | exact False.elim (ne hc)
  · rename_i h
    simp [mt (gate_iff ..).mpr h]

theorem rejected_iff (v x a w) : run v x a w = none ↔ ¬ Ready v x a w := by
  rw [←gate_iff]
  unfold run
  split <;> rename_i h <;> simp [h]

theorem fired_iff (v x a w r z) :
    run v x a w = some r ∧ r.cause = some z ↔
    Ready v x a w ∧ Grounded a w z ∧ Effect x a.changed z r := by
  rw [run_iff, Answer]
  constructor
  · rintro ⟨⟨h,⟨_,init⟩ | ⟨u,g,out⟩⟩,e⟩
    · rcases init with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> contradiction
    · have k : u = z := by
        cases hc : a.changed <;> simp [hc, Effect] at out <;> subst r <;> exact Option.some.inj e
      exact k ▸ ⟨h,g,out⟩
  · rintro ⟨h,g,out⟩
    refine ⟨⟨h,Or.inr ⟨z,g,out⟩⟩,?_⟩
    cases hc : a.changed <;> simp [hc, Effect] at out <;> subst r <;> rfl



theorem b900_scope (x : Document) (a : Term) (w : Watch) (z : Cause) :
    (run .commentary x {a with changed := .endRight} w =
        some ⟨some z,none,some x.two,none⟩ ∧
     run .commentary x {a with changed := .endDeal} w =
        some ⟨some z,none,none,none⟩) ↔
    Pair x.one x.two ∧ x.one.deal = a.deal ∧ x.two.deal = a.deal ∧
    Addressed x.one a.content ∧
    (localBook x a.deal = [x.one,x.two] ∨ localBook x a.deal = [x.two,x.one]) ∧
    a.permitted = true ∧ a.agreed = true ∧ Reliable a w ∧ Grounded a w z := by
  have result (c : Change) (b : Option Bond) :
      run .commentary x {a with changed := c} w = some ⟨some z,none,b,none⟩ ↔
      Ready .commentary x {a with changed := c} w ∧ Grounded a w z ∧
        Effect x c z ⟨some z,none,b,none⟩ := by
    change _ ↔ _ ∧ Grounded {a with changed := c} w z ∧ _
    rw [←fired_iff]
    exact (and_iff_left rfl).symm
  rw [result, result]
  simp [Ready, Valid, Listed, Window.Covered, Effect, Reliable, and_assoc]

theorem survival (v x a w r) (h : run v x a w = some r) :
    ((r.one = none ∧ r.cause.isSome = true ∧ r.two = some x.two ∧ r.continues = true) ↔
        a.changed = .endRight ∧ ∃ z, Grounded a w z) ∧
    ((r.one = none ∧ r.two = none ∧ r.continues = false) ↔
        a.changed = .endDeal ∧ ∃ z, Grounded a w z) ∧
    (r.two = some x.two ↔ r.continues = true) := by
  obtain ⟨_,⟨no,init⟩ | ⟨z,g,out⟩⟩ := (run_iff ..).mp h
  · rcases init with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [Report.continues, no]
  · have someFact : ∃ z, Grounded a w z := ⟨z,g⟩
    cases hc : a.changed <;> simp [hc, Effect] at out <;> subst r <;>
      simp [Report.continues, someFact]



theorem foreign_debt (v x a w r) (h : run v x a w = some r) (b : Bond)
    (other : b.deal ≠ a.deal) :
    b ∈ r.book x a.deal ↔ b ∈ x.opening := by
  obtain ⟨ok,out⟩ := (run_iff ..).mp h
  have neq (c : Bond) (hc : c.deal = a.deal) : b ≠ c :=
    fun e => other ((congrArg Bond.deal e).trans hc)
  have n := neq _ ok.1.2.1
  have m := neq _ ok.1.2.2.1
  have d := neq {x.one with units := x.revised} ok.1.2.1
  rcases out with ⟨_,init⟩ | ⟨z,_,effect⟩
  · rcases init with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
      simp [Report.book, Option.toList, List.mem_filter, n, m, other]
  · cases hc : a.changed <;> simp [hc, Effect] at effect <;> subst r <;>
      simp [Report.book, Option.toList, List.mem_filter, n, m, d, other]

theorem quotation_limit (x a w) (h : a.changed = .create ∨ a.changed = .endDeal) :
    run .quotation x a w = none := by
  rw [rejected_iff]
  rcases h with h | h <;> simp [Ready, Window.Covered, h]






def exercise (v : Source) (x : Document) (a : Term) (w : Watch) (e : Item (Key × Demand)) :=
  (run v x a w).any fun r =>
    r.cause.any fun z =>
      r.available == some e.what.2 && e.deal == a.deal && e.what.1 == x.one.key &&
      e.time.inside z.time w.now

theorem exercise_iff (v x a w e) :
    exercise v x a w e = true ↔ Ready v x a w ∧ a.changed = .use ∧
      e.deal = a.deal ∧ e.what.1 = x.one.key ∧
      Owes x.one e.what.2.against e.what.2.byWhom e.what.2.conduct
        e.what.2.object e.what.2.quantity ∧
      ∃ z, Grounded a w z ∧ z.time.through e.time = true ∧ e.time.through w.now = true := by
  have any_true {α : Type} (o : Option α) (p : α → Bool) :
      o.any p = true ↔ ∃ t, o = some t ∧ p t = true := by
    cases o <;> simp [Option.any]
  simp only [exercise, any_true, Bool.and_eq_true, beq_iff_eq, Moment.inside,
    ←demand_iff, exact_request]
  constructor
  · rintro ⟨r,h,z,k,⟨⟨avail,d⟩,i⟩,s,t⟩
    obtain ⟨ready,g,out⟩ := (fired_iff ..).mp ⟨h,k⟩
    have used : a.changed = .use ∧ x.one.answer = e.what.2 := by
      cases hc : a.changed <;> simp [hc, Effect] at out <;> subst r <;>
        simp at avail <;> exact ⟨rfl,avail⟩
    exact ⟨ready,used.1,d,i,used.2,z,g,s,t⟩
  · rintro ⟨ready,use,d,i,q,z,g,s,t⟩
    let r : Report := ⟨some z,some x.one,some x.two,some x.one.answer⟩
    have out : Effect x a.changed z r := by rw [use]; rfl
    exact ⟨r,((fired_iff ..).mpr ⟨ready,g,out⟩).1,z,rfl,⟨⟨congrArg some q,d⟩,i⟩,s,t⟩




def claim (v : Source) (x : Document) (a : Term) (w : Watch) (q : Outstanding.Request) :=
  (run v x a w).map fun r =>
    (r.one.toList ++ r.two.toList).any fun b =>
      b.deal == q.deal && b.key == q.key && b.matches q.body

theorem claim_iff (v x a w q) :
    claim v x a w q = some true ↔ ∃ r, Answer v x a w r ∧
      ∃ b, (r.one = some b ∨ r.two = some b) ∧ b.deal = q.deal ∧ b.key = q.key ∧
        Owes b q.body.against q.body.byWhom q.body.conduct q.body.object q.body.quantity := by
  have member (o : Option Bond) (b : Bond) : b ∈ o.toList ↔ o = some b := by
    cases o <;> simp [Option.toList, eq_comm]
  simp only [claim, ←run_iff]
  cases run v x a w <;> simp [List.any_eq_true, Joint.append,
    member, Bool.and_eq_true, beq_iff_eq, demand_iff, and_assoc]

theorem second_claim (v x a w r) (h : run v x a w = some r) (body : Demand) :
    claim v x a w ⟨a.deal,x.two.key,body⟩ = some true ↔
      r.continues = true ∧ Owes x.two body.against body.byWhom body.conduct body.object body.quantity := by
  obtain ⟨ok,out⟩ := (run_iff ..).mp h
  have key := ok.1.1.2.2.2.1
  have deal := ok.1.2.2.1
  rw [claim,h]
  rcases out with ⟨_,init⟩ | ⟨z,_,effect⟩
  · rcases init with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
      simp [Option.toList,Report.continues,key,deal,demand_iff]
  · cases hc : a.changed <;> simp [hc,Effect] at effect <;> subst r <;>
      simp [Option.toList,Report.continues,key,deal,demand_iff]

end Dogma.Conditions.Relation
