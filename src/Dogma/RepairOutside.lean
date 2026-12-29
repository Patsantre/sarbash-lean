import Dogma.RepairHistory



set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.Pay.Outside
open Rights (Case)

abbrev Items := List (Item Delivery)
def add (c : Default) (es : Items) := {c with history:=c.history++es}

def more (x : Case) (es : Items) :=
  {x with order:={x.order with c:=add x.order.c es}}

theorem filterAppend (k : Moment) (ys zs : Items) :
    ((ys++zs).filter (fun e => e.time.through k))=
      (ys.filter fun e => e.time.through k) ++ (zs.filter fun e => e.time.through k) := by
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    cases u : x.time.through k <;> simp [u,ih]

theorem same (c : Default) (es : Items) (t k : Moment) (a : k.through t=true)
    (j : ∀ e∈es,t.earlier e.time=true) :
    prior (add c es) k=prior c k := by
  have f : List.filter (fun e : Item Delivery => e.time.through k) es=[] := by
    apply List.filter_eq_nil.mpr
    intro e b v
    have g := j e b
    simp only [Moment.through_iff,Moment.before_iff] at a g v;omega
  simp only [prior,add,filterAppend,f,List.append_nil]

theorem unchanged (u : Rights.Basis) (x : Case) (es : Items) (ys : Log) (t : Moment)
    (date : x.order.j.start.through x.asOf=true)
    (later : ∀ e∈es,x.asOf.earlier e.time=true)
    (valid : Stable x t ys) (ok : Stable (more x es) t ys) :
    answers u (more x es) ys t=answers u x ys t := by
  have w := same x.order.c es x.asOf x.order.j.start date later
  have q := same x.order.c es x.asOf x.asOf
    ((Moment.through_iff ..).mpr (.inr ⟨rfl,Nat.le_refl _⟩)) later
  have good := (current ..).mpr valid
  have also := (current ..).mpr ok
  simp only [answers,good,also,if_true]
  have cv (ds : List Shares.Part) : coversPart (more x es) ds=coversPart x ds := by
    funext p
    simp only [coversPart,more,used,q]
    <;> rfl
  have s : Rights.set (more x es)=Rights.set x := by
    funext a
    simp only [Rights.set,more,Billing.sound,Billing.legal,opened,consider,omitted,w,q]
    <;> rfl
  simp only [compatible,cv,Rights.choices,Rights.valid,s]
  simp only [more,Rights.choices,Rights.valid,Rights.supports,Rights.unreplaced,
    Rights.set,Rights.linked,Rights.names,Rights.portions,Rights.costPart,Billing.ids,
    Billing.sound,Billing.finished,Billing.legal,Billing.rightBill,opened,completed,
    consider,omitted,form,proposal,breach,compatible,coversPart,matchesPart,debt,used,
    w,q]
  <;> rfl

end Dogma.Redress.Replacement.Repair.Pay.Outside
