import Dogma.SeparateActsPlans
set_option autoImplicit false

namespace Dogma.Secondary.Means.Instant.SeparateActs
open Offset Several

structure Basis (i : Input) (n : Nat) (s : Register.Ledger) : Prop where
  verified : Verified i.file
  heard : HearingAt i.file.docket i.file.time n
  ordered : Trace.Admissible i.file.inventory.posted
  posted : Path i {} i.file.inventory.posted s
  balanced : Reconciled i s



def prepare (i : Input) : Option (Nat × Register.Ledger) := do
  let f := i.file
  if check f && Trace.ordered f.inventory.posted then
    let n ← hear f.docket f.time
    let s ← replay i {} f.inventory.posted
    if audit i s then some (n,s) else none
  else none

theorem prepare_iff (i : Input) (n : Nat) (s : Register.Ledger) :
    prepare i = some (n,s) ↔ Basis i n s := by
  have guard_iff {α : Type} (b : Bool) (x : Option α) (y : α) :
      (if b then x else none) = some y ↔ b = true ∧ x = some y := by
    cases b <;> simp
  simp only [prepare,guard_iff,Bool.and_eq_true,check_iff,Trace.ordered_iff,
    bind,Option.bind_eq_some,hear_iff,replay_iff,audit_iff,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨v,t⟩,a,h,b,p,r,rfl,rfl⟩
    exact ⟨v,h,t,p,r⟩
  · rintro ⟨v,h,t,p,r⟩
    exact ⟨⟨v,t⟩,_,h,_,p,r,rfl,rfl⟩

variable {i : Input} {n : Nat} {s : Register.Ledger}

theorem conservation (h : Basis i n s) :
    Register.room s i.file.main + used i.file s = i.file.main.b.units ∧
    ∀ d, Way.net d ∈ i.file.roster →
      Register.room s d.opposite + Register.used s d.opposite.b.key = d.opposite.b.units := by
  have legal := (progress h.posted 0).1 (fun _ _ _ => Nat.zero_le _)
  refine ⟨Nat.sub_add_cancel (legal _ _ h.verified.recorded.1),?_⟩
  intro d m
  obtain ⟨_,_,_,_,_,_,a,_⟩ := h.verified.roster.filed _ m
  exact Nat.sub_add_cancel (legal _ _ a.1)

theorem bounds (h : Basis i n s) :
    n ≤ i.file.main.b.units ∧ used i.file s ≤ i.file.main.b.units :=
  ⟨(eligible _ _ _ h.heard).1,by have := (conservation h).1; omega⟩



theorem noOverdraft (h : Basis i n s) (m : Nat) (q : Plan i s m) :
    m + (s.money i.file.main.b.key + s.offset i.file.main.b.key) ≤ i.file.main.b.units := by
  have a := (Nat.le_min.mp ((plan_iff ..).mp q)).1
  exact Nat.le_trans (Nat.add_le_add_right a (used i.file s)) (Nat.le_of_eq (conservation h).1)



theorem firstStep (h : Basis i n s) (z : Nat) (pos : 0 < z)
    (le : z ≤ i.file.inventory.history.request.what.amount) :
    let a := i.file.inventory.history
    z ≤ n ↔
      (∃ last, a.request.what.deadline = some last ∧ last.earlier i.file.time = true ∧
        ¬∃ r t, a.answer = some r ∧ r.what.received = some t ∧ t.through last = true) ∨
      (∃ r t, a.answer = some r ∧ r.what.received = some t ∧ t.earlier i.file.time = true ∧
        z ≤ r.what.refused) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,e⟩ := h.heard
  rw [h.verified.first] at le ⊢
  rw [←e]
  exact schedule_iff .receipt _ _ z le pos



def report (v : Means.Reading) (i : Input) (n : Nat) (s : Register.Ledger) : Outcome :=
  let f := i.file
  let m := maximum i s
  {output v f n s with
    available := m
    limits := amounts v f.main.b.units n (used f s) m 0 f.docket.relation.bound}

def run (v : Means.Reading) (i : Input) :=
  (prepare i).map fun p => report v i p.1 p.2

def examine (v : Means.Reading) (i : Input) :=
  (run v i).map fun r => Evidence.conclude (ends r.limits) (answerAt i.file.demand.what.amount)

theorem run_iff (v : Means.Reading) (i : Input) (r : Outcome) :
    run v i = some r ↔ ∃ n s, Basis i n s ∧ report v i n s = r := by
  rw [run,Option.map_eq_some']
  constructor
  · rintro ⟨⟨a,b⟩,ok,rfl⟩; exact ⟨a,b,(prepare_iff ..).mp ok,rfl⟩
  · rintro ⟨a,b,h,rfl⟩; exact ⟨(a,b),(prepare_iff ..).mpr h,rfl⟩

theorem limits_iff (v : Means.Reading) (h : Basis i n s) (z : Nat) :
    (report v i n s).limits.allows z = true ↔
      ∃ x, Remaining i.file n s x ∧
        min i.file.docket.relation.bound (access v x (maximum i s)) = z :=
  fixedForm _ _ _ _ _ _ _ (bounds h).1 (bounds h).2



theorem correspondence (v : Means.Reading) (i : Input) (paid net left gate m x z : Nat) :
    (∃ s, prepare i = some (gate,s) ∧
      let r := report v i gate s
      r.cash = paid ∧ r.net = net ∧ r.left = left ∧ r.available = m ∧
      r.unpaidPart.has x ∧ min i.file.docket.relation.bound (access v x r.available) = z) ↔
    ∃ s, Basis i gate s ∧ s.money i.file.main.b.key = paid ∧ s.offset i.file.main.b.key = net ∧
      left + (paid+net) = i.file.main.b.units ∧ (Plan i s m ∧ ∀ q, Plan i s q → q ≤ m) ∧
      Remaining i.file gate s x ∧ min i.file.docket.relation.bound (access v x m) = z := by
  simp only [prepare_iff,report,output,← greatest]
  apply exists_congr
  intro u
  apply and_congr_right
  intro b
  rw [unpaid_iff _ _ _ _ (bounds b).1 (bounds b).2]
  have eq := (conservation b).1
  unfold used Register.used at eq
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl,a,c⟩
    exact ⟨rfl,rfl,eq,rfl,a,c⟩
  · rintro ⟨rfl,rfl,l,rfl,a,c⟩
    exact ⟨rfl,rfl,Nat.add_right_cancel (eq.trans l.symm),rfl,a,c⟩




def Allowed (v : Means.Reading) (i : Input) (s : Register.Ledger) (x z : Nat) :=
  z ≤ i.file.docket.relation.bound ∧ z ≤ x ∧
    match v with
    | .uncovered => ∀ m, Plan i s m → z + m ≤ x
    | .exhaust => ¬ Plan i s 1
    | .complete => ¬ Plan i s x

theorem allowed_iff (v : Means.Reading) (i : Input) (s : Register.Ledger)
    (x z : Nat) (pos : 0 < z) :
    Allowed v i s x z ↔ z ≤ min i.file.docket.relation.bound (access v x (maximum i s)) := by
  rw [Nat.le_min,size _ _ _ _ pos]
  cases v <;> simp [Allowed,plan_iff]
  · intro _ _
    exact ⟨fun h => h _ (Nat.le_refl _),fun h _ a => Nat.le_trans (Nat.add_le_add_left a _) h⟩
  · omega

theorem answers (v : Means.Reading) (i : Input) (e : Evidence)
    (ok : examine v i = some e) (a : Bool) :
    e.allows a = true ↔ ∃ n s x, Basis i n s ∧ Remaining i.file n s x ∧
      (a = true ↔ Allowed v i s x i.file.demand.what.amount) := by
  obtain ⟨r,j,rfl⟩ := Option.map_eq_some'.mp ok
  rw [Evidence.conclude_iff,ends_iff]
  have changeAnswer {n : Nat} {s : Register.Ledger} (b : Basis i n s) (x : Nat) :
      answerAt i.file.demand.what.amount
        (min i.file.docket.relation.bound (access v x (maximum i s))) = a ↔
      (a = true ↔ Allowed v i s x i.file.demand.what.amount) := by
    rw [allowed_iff _ _ _ _ _ b.verified.link.2.2.2.2.2.2.1]
    cases a <;> simp [answerAt]
  constructor
  · rintro ⟨z,l,k⟩
    obtain ⟨u,t,b,rfl⟩ := (run_iff ..).mp j
    obtain ⟨x,m,rfl⟩ := (limits_iff v b _).mp l
    exact ⟨u,t,x,b,m,(changeAnswer b _).mp k⟩
  · rintro ⟨u,t,x,b,m,y⟩
    rw [Option.some.inj (j.symm.trans ((run_iff v i _).mpr ⟨u,t,b,rfl⟩))]
    exact ⟨_,(limits_iff v b _).mpr ⟨x,m,rfl⟩,(changeAnswer b _).mpr y⟩

theorem intact (v : Means.Reading) (i : Input) (r : Outcome) (h : run v i = some r) :
    r.left + (r.cash+r.net) = i.file.main.b.units ∧ r.available ≤ r.left ∧
    (∃ z, r.limits.allows z = true) ∧
    ∀ z, r.limits.allows z = true → z ≤ r.left ∧ z ≤ r.gate ∧ z ≤ i.file.docket.relation.bound := by
  obtain ⟨a,u,b,rfl⟩ := (run_iff ..).mp h
  obtain ⟨d,p⟩ := bounds b
  refine ⟨(conservation b).1,Nat.min_le_left ..,?_,?_⟩
  · exact ⟨_,(limits_iff v b _).mpr ⟨_,(live _ _ _ 0 d p).1,rfl⟩⟩
  · intro z l
    have k := notSpent v _ _ _ (maximum i u) 0 i.file.docket.relation.bound z d p l
    exact ⟨Nat.le_sub_of_add_le k.1,k.2⟩

theorem blocked (v : Means.Reading) (h : Basis i n s)
    (q : Plan i s (min n (Register.room s i.file.main))) (z : Nat) :
    (report v i n s).limits.allows z = true ↔ z = 0 := by
  constructor
  · exact fun a => allCovered v _ _ _ (maximum i s) 0 i.file.docket.relation.bound z
      (bounds h).1 (bounds h).2 (Nat.le_trans ((plan_iff ..).mp q) (Nat.le_max_left ..)) a
  · rintro rfl
    have l := (live _ _ _ 0 (bounds h).1 (bounds h).2).2
    apply (limits_iff v h _).mpr
    refine ⟨min n (Register.room s i.file.main),l,?_⟩
    rw [(endpoints ..).2.1 ((plan_iff ..).mp q)]
    simp



theorem excess (v : Means.Reading) (i : Input) (r : Outcome) (h : run v i = some r)
    (over : r.left < i.file.demand.what.amount ∨ r.gate < i.file.demand.what.amount ∨
      i.file.docket.relation.bound < i.file.demand.what.amount) :
    examine v i = some .no := by
  obtain ⟨_,_,⟨z,l⟩,bounded⟩ := intact v i r h
  have all (x : Nat) (a : r.limits.allows x = true) :
      answerAt i.file.demand.what.amount x = false := by
    have := bounded x a
    simp [answerAt]
    omega
  have neg (e : Evidence) : e = .no ↔ e.allows false = true ∧ ¬e.allows true = true := by
    cases e <;> decide
  rw [examine,h,Option.map,Option.some.injEq,neg,Evidence.conclude_iff,
    Evidence.conclude_iff,ends_iff,ends_iff]
  refine ⟨⟨z,l,all _ l⟩,?_⟩
  rintro ⟨x,a,t⟩
  rw [all x a] at t
  contradiction

theorem aboveDebt (v : Means.Reading) (h : Basis i n s)
    (over : i.file.main.b.units < i.file.demand.what.amount) :
    examine v i = some .no := by
  apply excess v i _ ((run_iff ..).mpr ⟨n,s,h,rfl⟩)
  exact Or.inr (Or.inl (Nat.lt_of_le_of_lt (bounds h).1 over))

end Dogma.Secondary.Means.Instant.SeparateActs
