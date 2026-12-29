import Dogma.CommonFrame



set_option autoImplicit false
namespace Dogma.CommonFrame.Installment
open Standard
structure Interval where
  first : Moment
  last : Moment
  deriving DecidableEq, Repr

def bound (a : Relation) (x : Demand) (c : Moment) (e : Quality.Event) :=
  describes a x && (along a x.against x.byWhom).direct e.act &&
    decide (e.act.what.units≤a.file.face) && e.act.time.through c

def Fits (a : Relation) (x : Demand) (c : Moment) (e : Quality.Event) :=
  Describes a x ∧ e.act.deal=a.file.deal ∧ e.act.what.forKey=a.file.key ∧
    x.against=e.act.what.giver ∧ x.byWhom=e.act.what.recipient ∧
    a.mode=.doAct ∧ a.file.object=e.act.what.object ∧
    0<e.act.what.units ∧ e.act.what.units≤a.file.face ∧ e.act.time.through c=true

theorem belongs (a x c e) : bound a x c e=true ↔ Fits a x c e := by
  simp only [bound,Fits,Bool.and_eq_true,describes_iff,direct_iff,Qualifies,Owes,along,
    Plural.File.route,and_assoc,eq_self_iff_true,true_and,decide_eq_true_eq]

structure ReadingAt where
  stamp : Moment
  place : Nat
  onTime : Bool
  approvedPlace : Evidence
  delivered : Bool
  offered : Nat
  left : Nat
  deriving Repr, DecidableEq

def read (a : Relation) (x : Demand) (v : Reading) (ps : List Rule) (w : Interval)
    (c : Moment) (e : Quality.Event) : Option ReadingAt :=
  let o : Quality.Order := ⟨along a x.against x.byWhom,w.last,ps⟩
  let q := Quality.inspect v o e
  if bound a x c e then some ⟨e.act.time,e.place,w.first.through e.act.time && q.time,
    q.place,q.receipt,e.act.what.units,(Quality.count o e c).openAmount⟩ else none

theorem result (a x v ps w c e z) : read a x v ps w c e=some z ↔
    Fits a x c e ∧ z=⟨e.act.time,e.place,w.first.through e.act.time && e.act.time.through w.last,
      response v ps e.place,e.received,e.act.what.units,
      if e.received then a.file.face-e.act.what.units else a.file.face⟩ := by
  cases k : bound a x c e with
  | false => simp [read,←belongs,k]
  | true =>
    have m := (Bool.and_eq_true ..).mp k
    have b := ((Bool.and_eq_true ..).mp m.1).1
    have d := ((Bool.and_eq_true ..).mp b).2
    cases t : e.received <;>
      simp [read,←belongs,k,Quality.inspect,Quality.count,t,balance,volume,d,settle,m.2,
        eq_comm (a:=z)] <;> rfl

theorem indifferent (a g x v ps w c e) :
    read (based a g) x v ps w c e=read a x v ps w c e := by
  cases k : e.received <;> simp only [read,Quality.count,k,Bool.false_eq_true,if_false,if_true,balance,volume] <;> rfl

theorem amount {a x v ps w c e z} (h : read a x v ps w c e=some z) :
    z.left+(if z.delivered then z.offered else 0)=a.file.face := by
  obtain ⟨m,rfl⟩ := (result ..).mp h
  have u := m.2.2.2.2.2.2.2.2.1
  cases k : e.received <;> simp [k,Nat.sub_add_cancel u]
end Dogma.CommonFrame.Installment
