import Dogma.WireExact



set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Plural.HolderCoincidence.Exact
open Active External External.Schedule BurdenSeveral BurdenSeveral.Portions
open ShareBack Contract
open External.Schedule.Expense (Request names duty size othersDue)

theorem conserved {b} (g : Dated b) (ys : List Wire) :
    let l := book b.r ys
    l.used+l.byOthers+l.unpaid=size b.r := by
  dsimp only
  rw [←g.total]
  simp only [book]
  induction Payout.rights b.r with
  | nil => rfl
  | cons k ks ih =>
    have t : taken b.r ys (Payout.own b.r) k + taken b.r ys (foreignPart b.r) k +
        unpaid b.r ys k = Portions.due b.r k := conservation ..
    simp only [sumOf]
    omega

theorem full_iff {b} (g : Dated b) (ys : List Wire) :
    (book b.r ys).used=size b.r ↔ Paid b.r ys := by
  have h : (book b.r ys).used=size b.r ↔
      (book b.r ys).unpaid=0 ∧ (book b.r ys).byOthers=0 := by
    have c := conserved g ys
    dsimp only at c
    omega
  rw [h]
  simp only [book,Payout.zeroSum,unpaid,Nat.sub_eq_zero_iff_le,Paid,ge_iff_le]
  exact ⟨fun ⟨a,c⟩ k m => ⟨a k m,c k m⟩,
    fun f => ⟨fun k m => (f k m).1, fun k m => (f k m).2⟩⟩

def assignment (b : Record) := (read b).bind Payout.Answer.internal
def allocation (b : Record) := (assignment b).bind fun
  | .ordinary s => some s
  | .agreed _ _ => none
def recourse (b : Record) (p : Person) :=
  (allocation b).bind fun s => if p∈s.people then some s.each else none

structure Basis (b : Record) : Prop where
  dated : Dated b
  stable : Stable b.r
  payment : ∀ ys, Within (rows b.r) ys → Paid b.r ys
  money : ∃ k, (duty b.r).object=.money k
  cost : b.r.expense=.yes
  complete : b.r.full=.yes
  ordered : Trace.Admissible b.r.internal
  first : ∀ e∈b.r.internal, insideTransfer (duty b.r) b.r.x.asOf e=false
  separate : Payout.Separate b.r

def DefaultRule (b : Record) := Basis b ∧ ∀ d, ¬Expense.Applies b.r d

theorem ready_iff (b) :
    consistent b = true ∧ Payout.ready b.r (book b.r (rows b.r))=true ↔ Basis b := by
  simp only [consistent_iff,Payout.ready,Bool.and_eq_true,beq_iff_eq,Foreign.money_iff,Trace.ordered_iff,
    List.all_eq_true,Bool.not_eq_true',Payout.separate_iff,and_assoc]
  constructor
  · rintro ⟨g,s,u,m,c,d,i,f,a⟩
    exact ⟨g,s,fun ys p => (full_iff g ys).mp (by rw [(s ys p).1,u]),m,c,d,i,f,a⟩
  intro h
  exact ⟨h.dated,h.stable,(full_iff h.dated _).mpr (h.payment _ (original _)),h.money,
    h.cost,h.complete,h.ordered,h.first,h.separate⟩

private theorem terms (r l u) :
    Payout.settle r l=some u ↔ Payout.ready r l=true ∧ Payout.Allowed r u := by
  constructor
  · intro h
    unfold Payout.settle at h
    split at h
    · rename_i yes
      refine ⟨yes,?_⟩
      split at h
      · rename_i no
        cases h
        exact ⟨(Payout.noText ..).mp no,rfl⟩
      · split at h
        · rename_i one
          obtain ⟨z,e,rfl⟩ := Option.map_eq_some.mp h
          exact ⟨(Expense.unique ..).mp one,e⟩
        contradiction
    contradiction
  rintro ⟨yes,a⟩
  rw [Payout.settle,if_pos yes]
  cases u with
  | ordinary s =>
    obtain ⟨t,rfl⟩ := a
    rw [(Payout.noText ..).mpr t]
  | agreed d z =>
    obtain ⟨t,e⟩ := a
    simp only [Payout.selected t,(Expense.unique ..).mpr t,if_true,e,Option.map]

theorem assignment_iff (b u) : assignment b=some u ↔ Basis b ∧ Payout.Allowed b.r u := by
  have a : assignment b=some u ↔ consistent b = true ∧ Payout.settle b.r (book b.r (rows b.r))=some u := by
    cases h : consistent b <;> simp [assignment,read,h,answer]
  rw [a,terms,←and_assoc,ready_iff]

theorem allocation_iff (b s) : allocation b=some s ↔ DefaultRule b ∧ s=Payout.shares b.r := by
  have e : allocation b=some s ↔ assignment b=some (.ordinary s) := by
    cases h : assignment b with
    | none => simp [allocation,h]
    | some a => cases a <;> simp [allocation,h]
  rw [e,assignment_iff,Payout.Allowed,DefaultRule,and_assoc]

theorem recourse_iff (b p q) : recourse b p=some q ↔ DefaultRule b ∧
    p∈names b.r ∧ p≠b.r.payer ∧ q.total=(duty b.r).face ∧ q.count=(names b.r).length := by
  cases q
  simp [recourse,Option.bind_eq_some,allocation_iff,Payout.shares,Expense.othersDue,List.mem_filter,
    ite_some_none_eq_some,Expense.unit,and_assoc]
  intros; exact and_congr eq_comm eq_comm

theorem integer_iff (b p n) : (recourse b p).bind Ratio.integer=some n ↔
    DefaultRule b ∧ p∈names b.r ∧ p≠b.r.payer ∧ n*(names b.r).length=(duty b.r).face := by
  simp only [Option.bind_eq_some,recourse_iff,Plural.integer_iff]
  constructor
  · rintro ⟨q,⟨a,i,k,t,c⟩,_,e⟩
    exact ⟨a,i,k,by rw [←c,←t,e]⟩
  rintro ⟨a,i,k,e⟩
  exact ⟨Expense.unit b.r,⟨a,i,k,rfl,rfl⟩,Nat.zero_lt_succ _,e⟩

theorem ownPart {b s} (h : allocation b = some s) :
    s.ownPart = s.each ∧ s.ownPart.total=(duty b.r).face ∧
    s.ownPart.count=(names b.r).length ∧ recourse b b.r.payer = none := by
  obtain ⟨_,rfl⟩ := (allocation_iff ..).mp h
  refine ⟨rfl,rfl,rfl,?_⟩
  cases g : recourse b b.r.payer with
  | none => rfl
  | some q => exact (((recourse_iff ..).mp g).2.2.1 rfl).elim

end Dogma.Plural.HolderCoincidence.Exact
