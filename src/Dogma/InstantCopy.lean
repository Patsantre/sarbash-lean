import Dogma.NegotiationTime
import Dogma.EventKeys




set_option autoImplicit false
namespace Dogma.Faith.Negotiations.PriceUse.Instant
open Duration (Shift)
open Interest (File Use)

structure Copy where
  signed : Negotiations.Act
  offer : Key
  version : Key
  debt : Bond
  currency : Nat
  due : Moment
  deriving DecidableEq

def entry (f : File) (d : Copy) : Interest.Agreement :=
  ⟨⟨d.debt.source,f.c.deal,d.signed.time,⟨f.c.left,f.c.right,.contract⟩⟩,
    d.version,d.offer,d.signed.uid⟩

def plain (f : File) (d : Copy) : File :=
  {f with log:=[f.offer,d.signed],accepted:=none}
def marked (f : File) (d : Copy) : File :=
  {f with log:=[f.offer,d.signed,(entry f d).close],accepted:=some (entry f d)}

def forms (f : File) (d : Copy) :=
  decide (f.log=[f.offer,d.signed] ∧ f.accepted=none) ||
  decide (f.log=[f.offer,d.signed,(entry f d).close] ∧ f.accepted=some (entry f d))

theorem form_iff (f d) : forms f d=true ↔ f=plain f d ∨ f=marked f d := by
  cases f
  simp [forms,plain,marked]

def valid (x : Input) (d : Copy) (u : Use) (y : Shift) :=
  let f := x.file
  let z := plain f d
  forms f d && Interest.usable z &&
  returned f.c f.cut (Interest.seen z) f.offer d.signed &&
  d.offer==f.offer.uid && d.version==f.clause.version &&
  decide (f.reading=some u) && Interest.invoked z (entry f d) u &&
  EventKeys.distinct [f.offer.uid,d.signed.uid,d.debt.source,u.act.uid] &&
  Duration.valid x y && decide (y.obligation=d.debt) && d.debt.basis==.agreement &&
  d.debt.object==.money d.currency && d.debt.units==x.price.original &&
  y.first==d.due && decide (x.payment=none)

def Matched (x : Input) (d : Copy) (u : Use) (y : Shift) : Prop :=
  let f := x.file
  let z := plain f d
  (f=plain f d ∨ f=marked f d) ∧ Interest.Admissible z ∧
  d.signed ∈ Interest.seen z ∧ Here f.c f.cut d.signed ∧
  (∀ j ∈ closes f.c f.cut (Interest.seen z), d.signed.time.through j.time=true) ∧
  signs f.offer d.signed=true ∧ d.offer=f.offer.uid ∧ d.version=f.clause.version ∧
  f.reading=some u ∧ Interest.Invocation z (entry f d) u ∧
  EventKeys.Unique [f.offer.uid,d.signed.uid,d.debt.source,u.act.uid] ∧
  Duration.valid x y=true ∧ y.obligation=d.debt ∧ d.debt.basis=.agreement ∧
  d.debt.object=.money d.currency ∧ d.debt.units=x.price.original ∧
  y.first=d.due ∧ x.payment=none

theorem valid_iff (x d u y) : valid x d u y=true ↔ Matched x d u y := by
  simp only [valid,Matched,Bool.and_eq_true,form_iff,Interest.usable_iff,returned,
    visible_iff,List.all_eq_true,decide_eq_true_eq,beq_iff_eq,EventKeys.distinct_iff,
    Interest.invoked_iff,and_assoc]

theorem binds (x d u y) (p : valid x d u y=true) :
    y.obligation=d.debt ∧ y.first=d.due ∧ u.closeId=d.debt.source ∧
    d.signed.time.earlier u.act.time=true ∧ y.act=u.act.uid ∧
    0 < d.debt.units ∧ d.debt.units=x.price.claimed := by
  obtain ⟨_,_,_,_,_,_,_,_,e,h,_,v,w,_,_,a,t,_⟩ := (valid_iff ..).mp p
  obtain ⟨c,_,_,b,_,_,_,r,o,i,_⟩ := (Duration.fixed ..).mp v
  rw [e] at o
  cases o
  rw [w] at b
  exact ⟨w,t,h.1,h.2.2.2.2.2.2.1,i.symm,b,a.trans c⟩

end Dogma.Faith.Negotiations.PriceUse.Instant
