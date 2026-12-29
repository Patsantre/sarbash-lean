import Dogma.RecourseGoodsAccount



set_option autoImplicit false
namespace Dogma.Plural.RecourseGoods.Magnitude
open External External.Schedule ShareBack.Contract
open External.Schedule.Expense (Request duty names unit othersDue together)
open BurdenSeveral.Portions (holders sumOf)



def allowed (a : Review) :=
  let r := a.r
  decide (Payout.ledger r = some (Payout.filled r)) &&
    material (duty r).object && r.expense == .yes && r.full == .yes &&
    r.x.asOf.through a.cut && decide (wires (now a).x = wires r.x) &&
    Trace.ordered r.internal && Payout.separateRows (now a) &&
    r.internal.all (fun e => !insideTransfer (duty r) r.x.asOf e) &&
    decide (terms a = .general)



structure Origin (a : Review) : Prop where
  performance : Payout.Performance a.r
  goods : ∃ k, (duty a.r).object = .thing k
  outlay : a.r.expense = .yes
  complete : a.r.full = .yes
  dates : a.r.x.asOf.through a.cut = true
  closed : wires (now a).x = wires a.r.x
  ordered : Trace.Admissible a.r.internal
  separate : Payout.Separate (now a)
  clean : ∀ e ∈ a.r.internal, insideTransfer (duty a.r) a.r.x.asOf e = false
  ordinary : ∀ d, ¬ Expense.Applies (now a) d

theorem allowed_iff (a) : allowed a = true ↔ Origin a := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,Payout.performance_iff,
    material_iff,Bool.not_eq_true',beq_iff_eq,Trace.ordered_iff,Payout.separate_iff,
    List.all_eq_true,general_iff,and_assoc]
  exact ⟨fun ⟨p,g,e,f,t,w,o,s,c,b⟩ => ⟨p,g,e,f,t,w,o,s,c,b⟩,
    fun h => ⟨h.performance,h.goods,h.outlay,h.complete,h.dates,
      h.closed,h.ordered,h.separate,h.clean,h.ordinary⟩⟩



def share (a : Review) (p : Person) :=
  if allowed a && decide (p ∈ othersDue a.r) then some (unit a.r) else none

theorem share_iff (a p q) : share a p = some q ↔
    Origin a ∧ p ∈ names a.r ∧ p ≠ a.r.payer ∧
      q.total = (duty a.r).face ∧ q.count = (names a.r).length := by
  cases q
  simp [share,ite_some_none_eq_some,allowed_iff,Expense.othersDue,List.mem_filter,
    Expense.unit,and_assoc]
  intros
  exact and_congr eq_comm eq_comm

theorem proper {a} (h : Origin a) : Frame (duty a.r) :=
  ((JointDuty.determined_iff ..).mp h.performance.solidary).1

theorem deducted {a} (h : Origin a) :
    Many.Distinct (othersDue a.r) ∧ (othersDue a.r).length + 1 = (names a.r).length ∧
    defaultPart (duty a.r) .payers a.r.payer = some (unit a.r) ∧
    share a a.r.payer = none ∧
    (∀ p, share a p = some (unit a.r) ↔ p ∈ names a.r ∧ p ≠ a.r.payer) ∧
    (unit a.r).total + (together a.r).total = (duty a.r).face * (unit a.r).count := by
  have d := (proper h).1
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
  refine ⟨BurdenSeveral.distinctFilter d _,n,(Plural.default_iff ..).mpr ⟨proper h,m,rfl,rfl⟩,
    by simp [share,Expense.othersDue,List.mem_filter],?_,?_⟩
  · intro p
    rw [share_iff]
    exact ⟨fun g => ⟨g.2.1,g.2.2.1⟩, fun b => ⟨h,b.1,b.2,rfl,rfl⟩⟩
  change (duty a.r).face + (duty a.r).face * (othersDue a.r).length =
    (duty a.r).face * (names a.r).length
  rw [← n,Nat.mul_succ,Nat.add_comm]


theorem characterize (a) : Grounds a ↔ Origin a ∧
    Active.wholeThing (group a.r.x.c) = false ∧ a.fungible = .yes := by
  exact ⟨fun h => ⟨⟨h.performance,h.goods,h.outlay,h.complete,h.dates,h.closed,h.ordered,
      h.separate,h.clean,h.ordinary⟩,h.divisible,h.uniform⟩,
    fun ⟨h,d,f⟩ => ⟨h.performance,h.goods,d,f,h.outlay,h.complete,h.dates,h.closed,
      h.ordered,h.separate,h.clean,h.ordinary⟩⟩

theorem agrees {a p q} (h : portion a p = some q) : share a p = some q := by
  obtain ⟨g,j⟩ := (portion_iff ..).mp h
  exact (share_iff ..).mpr ⟨((characterize a).mp g).1,j⟩

theorem noPreference {a d} (s : Expense.Applies (now a) d) (p) : share a p = none := by
  have b : ¬ Origin a := fun h => h.ordinary d s
  simp [share,allowed_iff,b]

theorem established {a p q} (h : share a p = some q) :
    (∃ z, World a.r.x z) ∧ (∀ i j, about a.r.x.c i j = true →
      Schedule.balance a.r.x i j = some 0) ∧
    defaultPart (duty a.r) .payers p = some q := by
  obtain ⟨g,i,_,t,c⟩ := (share_iff ..).mp h
  have e := (Payout.performance_iff _).mpr g.performance
  exact ⟨present _ g.performance.valid,(Payout.discharged_iff e).mp rfl,
    (Plural.default_iff ..).mpr ⟨proper g,i,t,c⟩⟩

theorem regardless (a p quote uniform) :
    share {a with quote := quote, fungible := uniform} p = share a p := rfl

end Dogma.Plural.RecourseGoods.Magnitude
