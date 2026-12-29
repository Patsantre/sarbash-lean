import Dogma.WireExactClaim
import Dogma.CommonReading


set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Plural.HolderCoincidence.Exact.Shares
open Active External External.Schedule BurdenSeveral BurdenSeveral.Portions
open ShareBack Contract CommonReading
open External.Schedule.Expense (Request names duty size othersDue)

def part (b : Record) (ys : List Wire) :=
  (answer b.r ys).internal.bind fun
    | .ordinary s => some s
    | .agreed _ _ => none

theorem ordinary (r l s) :
    Payout.settle r l = some (.ordinary s) ↔
    Payout.ready r l = true ∧ (∀ d, ¬Expense.Applies r d) ∧ s = Payout.shares r := by
  rw [←Payout.noText]
  unfold Payout.settle
  cases Payout.ready r l with
  | false => simp
  | true =>
    cases Payout.firstText r with
    | none => simp [eq_comm]
    | some d =>
      simp only [if_true]
      split <;> simp [Option.map_eq_some']

def Conditions (r : Request) :=
  (∃ k, (duty r).object=.money k) ∧ r.expense=.yes ∧ r.full=.yes ∧
  Trace.Admissible r.internal ∧
  (∀ e∈r.internal, insideTransfer (duty r) r.x.asOf e=false) ∧
  Payout.Separate r ∧ ∀ d, ¬Expense.Applies r d

theorem part_iff {b} (d : Dated b) (ys s) :
    part b ys = some s ↔ Paid b.r ys ∧ Conditions b.r ∧ s=Payout.shares b.r := by
  have h : part b ys = some s ↔
      Payout.settle b.r (book b.r ys) = some (.ordinary s) := by
    unfold part answer
    cases k : Payout.settle b.r (book b.r ys) with
    | none => simp [k]
    | some a => cases a <;> simp [k]
  rw [h,ordinary]
  simp only [Payout.ready,Bool.and_eq_true,beq_iff_eq,full_iff d,Foreign.money_iff,
    Trace.ordered_iff,List.all_eq_true,Bool.not_eq_true',Payout.separate_iff,Conditions,and_assoc]

def result (b : Record) :=
  if header b then ask (sequences (rows b.r)) (part b) else .empty

theorem allOrders (b s) : result b = .one s ↔ Dated b ∧
    (∃ ys, Within (rows b.r) ys) ∧
    ∀ ys, Within (rows b.r) ys → part b ys = some s := by
  by_cases g : Dated b
  · simp only [result,header_iff,g,if_true,CommonReading.one,sequences_iff g.fresh,true_and]
  simp [result,header_iff,g]

def Default (b : Record) :=
  Dated b ∧ (∀ ys, Within (rows b.r) ys → Paid b.r ys) ∧ Conditions b.r

theorem result_iff (b s) :
    result b = .one s ↔ Default b ∧ s = Payout.shares b.r := by
  rw [allOrders]
  constructor
  · rintro ⟨d,⟨ys,u⟩,g⟩
    obtain ⟨_,k,e⟩ := (part_iff d ..).mp (g ys u)
    exact ⟨⟨d,fun y h => ((part_iff d ..).mp (g y h)).1,k⟩,e⟩
  rintro ⟨⟨d,h,m⟩,rfl⟩
  exact ⟨d,⟨_,original _⟩,fun y p => (part_iff d ..).mpr ⟨h y p,m,rfl⟩⟩

def allocation (b : Record) :=
  match result b with
  | .one s => some s
  | _ => none

theorem allocation_iff (b s) :
    allocation b = some s ↔ Default b ∧ s = Payout.shares b.r := by
  rw [←result_iff]
  unfold allocation
  cases result b <;> simp

theorem strict (b s) : Exact.allocation b = some s ↔
    allocation b = some s ∧ Stable b.r := by
  rw [Exact.allocation_iff,allocation_iff]
  constructor
  · rintro ⟨⟨h,g⟩,l⟩
    exact ⟨⟨⟨h.dated,h.payment,h.money,h.cost,h.complete,h.ordered,h.first,h.separate,g⟩,l⟩,
      h.stable⟩
  rintro ⟨⟨⟨d,p,m,c,u,o,f,a,g⟩,l⟩,s⟩
  exact ⟨⟨⟨d,s,p,m,c,u,o,f,a⟩,g⟩,l⟩

def recourse (b : Record) (p : Person) :=
  (allocation b).bind fun s => if p∈s.people then some s.each else none

theorem recourse_iff (b p q) : recourse b p = some q ↔ Default b ∧
    p∈names b.r ∧ p≠b.r.payer ∧ q.total=(duty b.r).face ∧ q.count=(names b.r).length := by
  cases q
  simp [recourse,Option.bind_eq_some,allocation_iff,Payout.shares,Expense.othersDue,List.mem_filter,
    ite_some_none_eq_some,Expense.unit,and_assoc]
  intros; exact and_congr eq_comm eq_comm

theorem prior (b p q) :
    Exact.recourse b p = some q ↔ recourse b p = some q ∧ Stable b.r := by
  simp only [Exact.recourse,recourse,Option.bind_eq_some,strict]
  exact ⟨fun ⟨s,⟨h,r⟩,u⟩ => ⟨⟨s,h,u⟩,r⟩,fun ⟨⟨s,h,u⟩,r⟩ => ⟨s,⟨h,r⟩,u⟩⟩

theorem own {b s} (h : allocation b = some s) :
    s.ownPart = s.each ∧ s.ownPart.total=(duty b.r).face ∧
    s.ownPart.count=(names b.r).length ∧ recourse b b.r.payer = none := by
  obtain ⟨_,rfl⟩ := (allocation_iff ..).mp h
  refine ⟨rfl,rfl,rfl,?_⟩
  cases g : recourse b b.r.payer with
  | none => rfl
  | some q => exact (((recourse_iff ..).mp g).2.2.1 rfl).elim

end Dogma.Plural.HolderCoincidence.Exact.Shares
