import Dogma.SeparateActs
import Dogma.MeansJointCall





set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.SeparateActs.Call
open Offset Several

structure Admitted (w : Called.Calendar) (i : Input) (n : Nat) (s : Register.Ledger) : Prop where
  verified : Verified i.file
  heard : Called.Admission w i.file.docket i.file.time n
  ordered : Trace.Admissible i.file.inventory.posted
  posted : Path i {} i.file.inventory.posted s
  balanced : Reconciled i s

def openAt (w : Called.Calendar) (i : Input) : Option (Nat × Register.Ledger) := do
  let f := i.file
  if check f && Trace.ordered f.inventory.posted then
    let n ← Called.pre w f.docket f.time
    let s ← replay i {} f.inventory.posted
    if audit i s then some (n,s) else none
  else none

theorem openAt_iff (w i n s) :
    openAt w i = some (n,s) ↔ Admitted w i n s := by
  have guard_iff {α : Type} (b : Bool) (x : Option α) (y : α) :
      (if b then x else none) = some y ↔ b = true ∧ x = some y := by
    cases b <;> simp
  simp only [openAt,guard_iff,Bool.and_eq_true,check_iff,Trace.ordered_iff,
    bind,Option.bind_eq_some,Called.pre_iff,replay_iff,audit_iff,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨v,t⟩,a,h,b,p,r,rfl,rfl⟩
    exact ⟨v,h,t,p,r⟩
  · rintro ⟨v,h,t,p,r⟩
    exact ⟨⟨v,t⟩,_,h,_,p,r,rfl,rfl⟩

variable {i : Input} {w : Called.Calendar} {n : Nat} {s : Register.Ledger}

theorem paid (h : Admitted w i n s) :
    Register.room s i.file.main + used i.file s = i.file.main.b.units ∧
    ∀ d, Way.net d ∈ i.file.roster →
      Register.room s d.opposite + Register.used s d.opposite.b.key = d.opposite.b.units := by
  have legal := (progress h.posted 0).1 (fun _ _ _ => Nat.zero_le _)
  refine ⟨Nat.sub_add_cancel (legal _ _ h.verified.recorded.1),?_⟩
  intro d m
  obtain ⟨_,_,_,_,_,_,a,_⟩ := h.verified.roster.filed _ m
  exact Nat.sub_add_cancel (legal _ _ a.1)

theorem possible (h : Admitted w i n s) (m : Nat) (a : Plan i s m) :
    m + used i.file s ≤ i.file.main.b.units := by
  have left := (Nat.le_min.mp ((plan_iff ..).mp a)).1
  exact Nat.le_trans (Nat.add_le_add_right left _) (Nat.le_of_eq (paid h).1)

theorem boundsOf (h : Admitted w i n s) :
    n ≤ i.file.main.b.units ∧ used i.file s ≤ i.file.main.b.units :=
  ⟨(Called.amountBound h.heard).1,by have := (paid h).1; omega⟩

def checkAt (w : Called.Calendar) (v : Means.Reading) (i : Input) :=
  (openAt w i).map fun p => report v i p.1 p.2

def verdict (w : Called.Calendar) (v : Means.Reading) (i : Input) :=
  (checkAt w v i).map fun r => Evidence.conclude (ends r.limits) (answerAt i.file.demand.what.amount)

theorem fixed (w v) (i : Input) (h : Called.fixed i.file.docket=true) :
    checkAt w v i = SeparateActs.run v i ∧ verdict w v i = SeparateActs.examine v i := by
  simp only [verdict,SeparateActs.examine,checkAt,SeparateActs.run,openAt,prepare,
    Called.fixedCase w _ _ h, and_self]

theorem entry (w v i r) : checkAt w v i = some r ↔
    ∃ n s, Admitted w i n s ∧ report v i n s = r := by
  rw [checkAt,Option.map_eq_some']
  constructor
  · rintro ⟨⟨a,b⟩,ok,rfl⟩; exact ⟨a,b,(openAt_iff ..).mp ok,rfl⟩
  · rintro ⟨a,b,h,rfl⟩; exact ⟨(a,b),(openAt_iff ..).mpr h,rfl⟩

theorem amount (v : Means.Reading) (h : Admitted w i n s) (z : Nat) :
    (report v i n s).limits.allows z = true ↔
      ∃ x, Remaining i.file n s x ∧
        min i.file.docket.relation.bound (access v x (maximum i s)) = z :=
  fixedForm _ _ _ _ _ _ _ (boundsOf h).1 (boundsOf h).2

theorem decided (v : Means.Reading) (w i) (a : Bool) :
    (∃ e, verdict w v i = some e ∧ e.allows a = true) ↔
    ∃ n s x, Admitted w i n s ∧ Remaining i.file n s x ∧
      (a = true ↔ Allowed v i s x i.file.demand.what.amount) := by
  have changeAnswer {n : Nat} {s : Register.Ledger} (b : Admitted w i n s) (x : Nat) :
      answerAt i.file.demand.what.amount
        (min i.file.docket.relation.bound (access v x (maximum i s))) = a ↔
      (a = true ↔ Allowed v i s x i.file.demand.what.amount) := by
    rw [allowed_iff _ _ _ _ _ b.verified.link.2.2.2.2.2.2.1]
    cases a <;> simp [answerAt]
  constructor
  · rintro ⟨e,j,y⟩
    obtain ⟨r,h,rfl⟩ := Option.map_eq_some'.mp j
    rw [Evidence.conclude_iff,ends_iff] at y
    obtain ⟨z,l,k⟩ := y
    obtain ⟨u,t,b,rfl⟩ := (entry ..).mp h
    obtain ⟨x,m,rfl⟩ := (amount v b _).mp l
    exact ⟨u,t,x,b,m,(changeAnswer b _).mp k⟩
  · rintro ⟨u,t,bx,b,m,y⟩
    unfold verdict
    rw [(entry ..).mpr ⟨u,t,b,rfl⟩]
    refine ⟨Evidence.conclude (ends (report v i u t).limits) (answerAt i.file.demand.what.amount),rfl,?_⟩
    rw [Evidence.conclude_iff,ends_iff]
    exact ⟨_,(amount v b _).mpr ⟨bx,m,rfl⟩,(changeAnswer b _).mpr y⟩

theorem noOpen (w v i n s) (h : Admitted w i n s)
    (q : Plan i s (min n (Register.room s i.file.main))) (z : Nat) :
    (report v i n s).limits.allows z = true ↔ z = 0 := by
  constructor
  · exact fun a => allCovered v _ _ _ (maximum i s) 0 i.file.docket.relation.bound z
      (boundsOf h).1 (boundsOf h).2 (Nat.le_trans ((plan_iff ..).mp q) (Nat.le_max_left ..)) a
  · rintro rfl
    have l := (live _ _ _ 0 (boundsOf h).1 (boundsOf h).2).2
    apply (amount v h _).mpr
    refine ⟨min n (Register.room s i.file.main),l,?_⟩
    rw [(endpoints ..).2.1 ((plan_iff ..).mp q)]
    simp

end Dogma.Secondary.Means.Instant.SeparateActs.Call
