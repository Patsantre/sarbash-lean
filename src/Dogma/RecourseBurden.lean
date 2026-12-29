import Dogma.GoodsMagnitudePrice



set_option autoImplicit false
namespace Dogma.Plural.RecourseGoods.Burden
open External External.Schedule ShareBack.Contract
open External.Schedule.Expense (Request duty names unit othersDue together)

def eligible (a : Review) :=
  let r := a.r
  decide (Payout.ledger r = some (Payout.filled r)) &&
    r.expense == .yes && r.full == .yes && r.x.asOf.through a.cut &&
    decide (wires (now a).x = wires r.x) && Trace.ordered r.internal &&
    Payout.separateRows (now a) &&
    r.internal.all (fun e => !insideTransfer (duty r) r.x.asOf e) &&
    decide (terms a = .general)

structure Entitled (a : Review) : Prop where
  performance : Payout.Performance a.r
  outlay : a.r.expense = .yes
  complete : a.r.full = .yes
  dates : a.r.x.asOf.through a.cut = true
  closed : wires (now a).x = wires a.r.x
  ordered : Trace.Admissible a.r.internal
  separate : Payout.Separate (now a)
  clean : ∀ e ∈ a.r.internal, insideTransfer (duty a.r) a.r.x.asOf e = false
  ordinary : ∀ d, ¬ Expense.Applies (now a) d

theorem eligible_iff (a) : eligible a = true ↔ Entitled a := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,Payout.performance_iff,
    Bool.not_eq_true',beq_iff_eq,Trace.ordered_iff,Payout.separate_iff,
    List.all_eq_true,general_iff,and_assoc]
  exact ⟨fun ⟨p,e,f,t,w,o,s,c,b⟩ => ⟨p,e,f,t,w,o,s,c,b⟩,
    fun h => ⟨h.performance,h.outlay,h.complete,h.dates,
      h.closed,h.ordered,h.separate,h.clean,h.ordinary⟩⟩

def share (a : Review) (p : Person) :=
  if eligible a && decide (p ∈ othersDue a.r) then some (unit a.r) else none

theorem share_iff (a p q) : share a p = some q ↔
    Entitled a ∧ p ∈ names a.r ∧ p ≠ a.r.payer ∧
      q.total = (duty a.r).face ∧ q.count = (names a.r).length := by
  cases q
  simp [share,ite_some_none_eq_some,eligible_iff,Expense.othersDue,List.mem_filter,
    Expense.unit,and_assoc]
  intros; exact and_congr eq_comm eq_comm

theorem supported {a p q} (h : share a p = some q) :
    (∃ z, World a.r.x z) ∧
    (∀ i j, about a.r.x.c i j = true → Schedule.balance a.r.x i j = some 0) ∧
    defaultPart (duty a.r) .payers p = some q ∧
    defaultPart (duty a.r) .payers a.r.payer = some q ∧ share a a.r.payer = none := by
  obtain ⟨g,i,_,t,c⟩ := (share_iff ..).mp h
  have e := (Payout.performance_iff _).mpr g.performance
  have fr : Frame (duty a.r) := ((JointDuty.determined_iff ..).mp g.performance.solidary).1
  exact ⟨present _ g.performance.valid,(Payout.discharged_iff e).mp rfl,
    (Plural.default_iff ..).mpr ⟨fr,i,t,c⟩,
    (Plural.default_iff ..).mpr ⟨fr,g.performance.payer,t,c⟩,
    by simp [share,Expense.othersDue,List.mem_filter]⟩

theorem goods (a p q) : Magnitude.share a p = some q ↔
    share a p = some q ∧ ∃ k, (duty a.r).object = .thing k := by
  rw [share_iff,Magnitude.share_iff]
  constructor
  · rintro ⟨h,d⟩
    exact ⟨⟨⟨h.performance,h.outlay,h.complete,h.dates,h.closed,h.ordered,h.separate,h.clean,
      h.ordinary⟩,d⟩,h.goods⟩
  rintro ⟨⟨h,d⟩,g⟩
  exact ⟨⟨h.performance,g,h.outlay,h.complete,h.dates,h.closed,h.ordered,h.separate,h.clean,
    h.ordinary⟩,d⟩


def fraction (a : Review) (p : Person) := (share a p).map fun q => Ratio.mk 1 q.count

theorem fraction_iff (a p n) : fraction a p = some ⟨1,n⟩ ↔ Entitled a ∧
    p ∈ names a.r ∧ p ≠ a.r.payer ∧ n = (names a.r).length := by
  rw [fraction,Option.map_eq_some']
  constructor
  · rintro ⟨q,h,k⟩
    obtain ⟨r,s,u,_,v⟩ := (share_iff ..).mp h
    cases k
    exact ⟨r,s,u,v⟩
  rintro ⟨r,s,u,rfl⟩
  exact ⟨unit a.r,(share_iff ..).mpr ⟨r,s,u,rfl,rfl⟩,rfl⟩

theorem deducted {a} (g : Entitled a) :
    Many.Distinct (othersDue a.r) ∧
    (othersDue a.r).length + 1 = (names a.r).length ∧
    (∀ p, fraction a p = some ⟨1,(names a.r).length⟩ ↔ p ∈ names a.r ∧ p ≠ a.r.payer) ∧
    (unit a.r).total + (together a.r).total = (duty a.r).face * (unit a.r).count := by
  have fr : Frame (duty a.r) := ((JointDuty.determined_iff ..).mp g.performance.solidary).1
  have d := fr.1
  have m := g.performance.payer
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
  refine ⟨BurdenSeveral.distinctFilter d _,n,fun p => by simp [fraction_iff,g],?_⟩
  change (duty a.r).face + (duty a.r).face * (othersDue a.r).length =
    (duty a.r).face * (names a.r).length
  rw [← n,Nat.mul_succ,Nat.add_comm]

theorem noPrice (a p quote uniform) :
    fraction {a with quote:=quote,fungible:=uniform} p = fraction a p := rfl

end Dogma.Plural.RecourseGoods.Burden
