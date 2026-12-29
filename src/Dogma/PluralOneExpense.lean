import Dogma.PluralShared
import Dogma.CashAtCut


set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Plural.External.Schedule.Expense
open Active ShareBack Contract

structure Request where
  x : History
  payer : Person
  holder : Person
  expense : Evidence
  full : Evidence
  signatures : List Acceptance := []
  internal : List Passive.Step := []
  deriving Repr, DecidableEq

def duty (r : Request) := file r.x.c
def size (r : Request) := (duty r).face*r.x.c.scale
def names (r : Request) := (duty r).group.payers.ids
def creditedAll (r : Request) :=
  watch r.x r.payer r.holder (Portion.payer r.payer)
def alone (r : Request) :=
  fromAll r.x.c && toAll r.x.c && about r.x.c r.payer r.holder &&
    creditedAll r==some (size r)

def Paid (r : Request) :=
  fromAll r.x.c=true ∧ toAll r.x.c=true ∧
  r.payer∈names r ∧ r.holder∈(duty r).group.holders.ids ∧
  Valid r.x ∧ ∀ z, World r.x z →
    credited r.x r.payer r.holder (Portion.payer r.payer) (size r) z = size r

theorem identified (r) : alone r=true ↔ Paid r := by
  simp only [alone,Bool.and_eq_true,beq_iff_eq,creditedAll,contribution,and_assoc]
  have a : about r.x.c r.payer r.holder=true ↔
      r.payer∈names r ∧ r.holder∈(duty r).group.holders.ids := endpoints ..
  constructor
  · rintro ⟨p,h,i,n,t,v,u⟩
    have eq : n=size r := (allOrEach _ _ _ _ p h i).mp t
    subst n
    exact ⟨p,h,(a.mp i).1,(a.mp i).2,v,u⟩
  · rintro ⟨p,h,i,j,v,u⟩
    have b := a.mpr ⟨i,j⟩
    exact ⟨p,h,b,_,(allOrEach _ _ _ _ p h b).mpr rfl,v,u⟩

theorem fixed (r) (h : Paid r) :
    balance r.x r.payer r.holder=some 0 ∧
    ∀ z,World r.x z →
      credited r.x r.payer r.holder (fun w => !(Portion.payer r.payer w)) (size r) z=0 ∧
      left r.x r.payer r.holder (size r) z=0 := by
  obtain ⟨p,j,i,k,v,b⟩ := h
  have ok : about r.x.c r.payer r.holder=true := (endpoints ..).mpr ⟨i,k⟩
  have t : ticks r.x.c r.payer r.holder=some (size r) := (allOrEach _ _ _ _ p j ok).mpr rfl
  have w := (within r.x r.payer r.holder (Portion.payer r.payer) (size r) (size r)
    ((contribution ..).mpr ⟨_,t,v,b⟩) t).2
  have z0 : ∀ z,World r.x z →
      credited r.x r.payer r.holder (fun w => !(Portion.payer r.payer w)) (size r) z=0 ∧
      left r.x r.payer r.holder (size r) z=0 := by
    intro z e
    have := w z e
    omega
  exact ⟨(remaining ..).mpr ⟨_,t,v,fun z e => (z0 z e).2⟩,z0⟩

theorem everyone (r) (h : Paid r) (d k) (ok : about r.x.c d k=true) :
    balance r.x d k=some 0 ∧
    watch r.x d k (Portion.payer r.payer)=some (size r) := by
  have a : about r.x.c r.payer r.holder=true := (endpoints ..).mpr ⟨h.2.2.1,h.2.2.2.1⟩
  have b : about r.x.c d r.holder=true := (endpoints ..).mpr ⟨((endpoints ..).mp ok).1,h.2.2.2.1⟩
  have c := ((identified ..).mpr h)
  simp only [alone,Bool.and_eq_true,beq_iff_eq] at c
  have m := (sameDebtors r.x r.payer d r.holder (Portion.payer r.payer) h.1 a b).2
  have n := (sameCreditors r.x d r.holder k (Portion.payer r.payer) h.2.1 b ok).2
  exact ⟨released _ _ _ _ _ (fixed _ h).1 h.1 h.2.1 a ok, n.symm.trans (m.symm.trans c.2)⟩

theorem byEither (r k) (h : Paid r) (m : k∈(duty r).group.holders.ids) :
    Paid {r with holder:=k} := by
  have ok : about r.x.c r.payer k=true := (endpoints ..).mpr ⟨h.2.2.1,m⟩
  exact (identified ..).mp (by
    simp only [alone,Bool.and_eq_true,beq_iff_eq]
    exact ⟨⟨⟨h.1,h.2.1⟩,ok⟩,(everyone r h _ _ ok).2⟩)

def confirmed (r : Request) :=
  alone r && Foreign.money (duty r).object && r.expense==.yes && r.full==.yes &&
    Trace.ordered r.internal && r.internal.all (fun e => !insideTransfer (duty r) r.x.asOf e)

def Known (r : Request) :=
  Paid r ∧ (∃ k,(duty r).object=.money k) ∧ r.expense=.yes ∧ r.full=.yes ∧
    Trace.Admissible r.internal ∧ ∀ e∈r.internal,insideTransfer (duty r) r.x.asOf e=false

theorem proved (r) : confirmed r=true ↔ Known r := by
  simp [confirmed,Known,identified,Foreign.money_iff,Trace.ordered_iff,List.all_eq_true,and_assoc]

end Dogma.Plural.External.Schedule.Expense
