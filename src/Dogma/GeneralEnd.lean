import Dogma.EndProtected
import Dogma.PerformanceCompletion
import Dogma.WindupReach
import Dogma.BackingEnd
set_option autoImplicit false
namespace Dogma.Personal.End.General
open Impediment (Cover)





structure Criterion (α : Type) where
  test : Dogma.Bond → Moment → α → Bool
  ordinary : Dogma.Bond → Moment → α → Prop
  exactFor : ∀ b t x, 0<b.units → (test b t x=true ↔ ordinary b t x)

variable {α : Type}
def ordinary (c : Criterion α) (z : Cover) (b : Dogma.Bond) (t : Moment) (x : α) :=
  if z.original=b ∧ Other.linked b z.surety t ∧ c.test b t x=true
  then some (0,0) else none

theorem ordinary_iff (c : Criterion α) (z b t x n m) :
    ordinary c z b t x=some (n,m) ↔
    z.original=b ∧ Other.linked b z.surety t ∧ c.ordinary b t x ∧ n=0 ∧ m=0 := by
  by_cases h : Other.linked b z.surety t
  · have v := c.exactFor b t x h.2.2.2.2.2.2.1
    by_cases e : z.original=b <;> cases g : c.test b t x <;>
      simp [ordinary,h,e,g,←v,eq_comm (a:=0)]
  · simp [ordinary,h]



theorem independent {β : Type} (c : Criterion α) (d : Criterion β)
    (z b t x y) (p : c.ordinary b t x) (q : d.ordinary b t y) :
    ordinary c z b t x=ordinary d z b t y := by
  by_cases k : Other.linked b z.surety t
  · have v := k.2.2.2.2.2.2.1
    simp [ordinary,k,(c.exactFor b t x v).mpr p,(d.exactFor b t y v).mpr q]
  · simp [ordinary,k]

def other : Criterion Other.Document := ⟨Other.certified,Other.Complete,Other.certificate⟩

theorem same (z b t x v ds n) :
    ordinary other z b t x=some (n,n) ↔ Other.Original.read z b t x v ds=some n := by
  simp [ordinary_iff,Other.Original.ended,other]

def delivered (b : Dogma.Bond) (t : Moment) (f : Accepted.File) :=
  f.order.claim==b && f.goods.act.time==t &&
  decide (Accepted.State.ended ∈ Accepted.Completion.read .delivery f t)

def Properly (b : Dogma.Bond) (t : Moment) (f : Accepted.File) :=
  f.order.claim=b ∧ f.goods.act.time=t ∧ f.otherGround=false ∧ Accepted.Proper f

theorem delivered_iff (b t f) : delivered b t f=true ↔ Properly b t f := by
  simp only [delivered,Properly,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    Accepted.Completion.direct,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro h
  simp [h,Moment.through]

def onDelivery : Criterion Accepted.File :=
  ⟨delivered,Properly,fun b t f _ => delivered_iff b t f⟩

inductive OrdinaryEvidence where
  | previous (x : Other.Document)
  | goods (f : Accepted.File)

def test (b : Dogma.Bond) (t : Moment) : OrdinaryEvidence → Bool
  | .previous x => other.test b t x
  | .goods f => delivered b t f

def Established (b : Dogma.Bond) (t : Moment) : OrdinaryEvidence → Prop
  | .previous x => Other.Complete b t x
  | .goods f => Properly b t f

def applied : Criterion OrdinaryEvidence :=
  ⟨test,Established,fun b t x h => by
    cases x with
    | previous a => exact Other.certificate b t a h
    | goods f => exact delivered_iff b t f⟩



def attachment (z : Cover) : Backing.Relation :=
  ⟨z.original,.surety,z.surety.guarantor,z.surety.lender,z.surety.debt,z.original.deal⟩

theorem tied {c : Criterion α} {z b t x n m} (r : ordinary c z b t x=some (n,m)) :
    Backing.Tied (attachment z) ∧ n=0 ∧ m=0 := by
  obtain ⟨rfl,⟨i,j,k,_,l,q,_⟩,_,rfl,rfl⟩ := (ordinary_iff ..).mp r
  exact ⟨⟨fun a => k (a.trans j),i.symm,rfl,j.symm,l,fun _ => q⟩,rfl,rfl⟩

theorem carried {c : Criterion α} {z b t x n m} (r : ordinary c z b t x=some (n,m))
    (d : Backing.Carry.File) (h : d.main=attachment z)
    (a : Backing.Carry.continueWith d=false) :
    Backing.Tied d.main ∧ Backing.Carry.status d true=.released := by
  rw [Backing.Carry.termination,h]
  exact ⟨(tied r).1,by simp [attachment],rfl,a⟩
end Dogma.Personal.End.General
