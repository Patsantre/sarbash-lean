import Dogma.RepairBalance
import Dogma.RepairRights



set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.Pay
open Shares (Part Units covered total left)
open Rights (Case Basis Expected Valid choices portions)

structure Applied where
  paid : Item Delivery
  pieces : Units
  deriving DecidableEq, Repr

abbrev Log := List Applied

def before (ys : Log) (t : Moment) := ys.filter fun p => p.paid.time.through t
def money (ys : Log) := ys.map Applied.paid
def assigned (ys : Log) := ys.bind Applied.pieces
def transferred (ys : Log) := ((money ys).map (fun e => e.what.units)).foldr Nat.add 0

def debt (x : Case) (d : Part) : Bond :=
  let b := x.order.c.q.debt
  ⟨d.id,b.deal,b.key,.derived b.key,b.debtor,b.creditor,.doAct,.money x.order.c.unit,d.pieces.length⟩

def used (x : Case) : Units :=
  x.order.opening.uid ::
  ((prior x.order.c x.asOf).map Item.uid ++
    (match x.starts with | .placed => [] | .complete _ a => [a.uid]) ++
    (match x.expense with
    | none => []
    | some a => a.cost.invoice.uid :: (Billing.present a.cost x.asOf).map Item.uid))



def steady (x : Case) (t : Moment) (ys : Log := []) :=
  let c := x.order.c
  let es := prior c t
  x.asOf.through t && Trace.ordered es && EventKeys.disjoint (money (before ys t)) es &&
    (es.all fun e => e.time.through x.asOf ||
      (decide (e.uid ∉ used x) && !c.q.debt.direct (creditedAs c.q.debt e))) &&
    x.expense.all (fun a =>
      (Billing.present a.cost t).all fun e => e.time.through x.asOf)

def Stable (x : Case) (t : Moment) (ys : Log := []) :=
  let c := x.order.c
  x.asOf.through t=true ∧ Trace.Admissible (prior c t) ∧
    (∀ p∈money (before ys t), ∀ e∈prior c t,p.uid≠e.uid) ∧
    (∀ e∈prior c t,e.time.through x.asOf=true ∨
      e.uid ∉ used x ∧ ¬Qualifies c.q.debt (creditedAs c.q.debt e)) ∧
    ∀ a,x.expense=some a → ∀ e∈Billing.present a.cost t,e.time.through x.asOf=true

theorem current (x t ys) : steady x t ys=true ↔ Stable x t ys := by
  have p (b : Bond) (e : Item Delivery) : (!b.direct e)=true ↔ ¬Qualifies b e := by
    rw [←direct_iff];simp
  cases e : x.expense <;>
    simp only [steady,Stable,e,Bool.and_eq_true,Trace.ordered_iff,EventKeys.disjoint_iff,
      Option.all,List.all_eq_true,Bool.or_eq_true,p,decide_eq_true_eq] <;>
    simp [List.all_eq_true,and_assoc]

def matchesPart (x : Case) (p : Applied) (d : Part) :=
  (debt x d).direct p.paid && (p.pieces.all fun n => decide (n∈d.pieces))

def coversPart (x : Case) (ds : List Part) (p : Applied) :=
  x.asOf.earlier p.paid.time && decide (p.paid.uid ∉ used x) &&
  p.paid.what.units==p.pieces.length && EventKeys.distinct p.pieces &&
  ds.any (matchesPart x p)

def Applies (u : Basis) (x : Case) (b : Bool) (p : Applied) :=
  x.asOf.earlier p.paid.time=true ∧ p.paid.uid ∉ used x ∧
  p.paid.what.units=p.pieces.length ∧ EventKeys.Unique p.pieces ∧
  ∃ d,Expected u x b d ∧ Qualifies (debt x d) p.paid ∧ ∀ n∈p.pieces,n∈d.pieces

theorem applies (u x b p) : coversPart x (portions u x b) p=true ↔ Applies u x b p := by
  simp [coversPart,Applies,matchesPart,List.any_eq_true,List.all_eq_true,
    Rights.part,direct_iff,EventKeys.distinct_iff,and_assoc]

def compatible (x : Case) (ds : List Part) (ys : Log) :=
  Trace.ordered (money ys) && ys.all (coversPart x ds)

def Journal (u : Basis) (x : Case) (b : Bool) (ys : Log) :=
  Trace.Admissible (money ys) ∧ ∀ p∈ys,Applies u x b p

theorem journal (u x b ys) :
    compatible x (portions u x b) ys=true ↔ Journal u x b ys := by
  simp [compatible,Journal,Trace.ordered_iff,List.all_eq_true,applies]

theorem coveredPart (u x b ys) (h : Journal u x b ys) :
    ∀ n∈assigned ys,n∈covered (portions u x b) := by
  intro n k
  obtain ⟨p,z,a⟩ := (Dogma.Joint.collect ..).mp k
  obtain ⟨_,_,_,_,d,f,_,q⟩ := h.2 p z
  exact (Shares.eligible ..).mpr ⟨d,(Rights.part ..).mpr f,q n a⟩

theorem cash (u x b ys) (h : Journal u x b ys) :
    transferred ys=(assigned ys).length := by
  have j := h.2
  clear h
  induction ys with
  | nil => rfl
  | cons p ps ih =>
    have r := (j p (List.mem_cons_self ..)).2.2.1
    have t := ih (fun q f => j q (List.mem_cons_of_mem _ f))
    change p.paid.what.units + transferred ps=(p.pieces ++ assigned ps).length
    rw [r,t,List.length_append]

structure Result where
  due : Nat
  sent : Nat
  applied : Nat
  balance : Nat
  repeated : Nat
  deriving DecidableEq,Repr

def statement (ds : List Part) (ys : Log) : Result :=
  let a := assigned ys
  let n := (Shares.once a).length
  ⟨total ds,transferred ys,n,(left (covered ds) a).length,transferred ys-n⟩

theorem accounts (u x b ys) (h : Journal u x b ys) :
    let a := statement (portions u x b) ys
    a.balance+a.applied=a.due ∧ a.applied+a.repeated=a.sent ∧
      (a.repeated=0 ↔ EventKeys.Unique (assigned ys)) := by
  have l := Shares.net _ _ (Shares.distinct _) (coveredPart _ _ _ _ h)
  have m := Shares.capped (assigned ys)
  simp only [statement,Shares.total,cash _ _ _ _ h,← Shares.amount]
  exact ⟨l,by omega,by omega⟩

def answers (u : Basis) (x : Case) (ys : Log) (t : Moment) :=
  let zs := before ys t
  if steady x t ys then
    ((choices u x).filter (fun w => compatible x w.2 zs)).map
      fun w => (w.1,statement w.2 zs)
  else []

theorem rights (u x ys t b r) : (b,r)∈answers u x ys t ↔
    Stable x t ys ∧ Valid x ∧ x.liable.allows b=true ∧
    Journal u x b (before ys t) ∧ statement (portions u x b) (before ys t)=r := by
  cases e : steady x t ys <;> simp only [answers,e,if_false,Bool.false_eq_true,if_true,←current]
  · simp
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨j,ds⟩,m,h⟩
    obtain ⟨w,z⟩ := List.mem_filter.mp m
    obtain ⟨a,d,rfl⟩ := (Rights.choice ..).mp w
    cases h
    exact ⟨True.intro,a,d,(journal ..).mp z,rfl⟩
  rintro ⟨_,a,d,k,rfl⟩
  exact ⟨(b,portions u x b),List.mem_filter.mpr ⟨(Rights.choice ..).mpr ⟨a,d,rfl⟩,
    (journal ..).mpr k⟩,rfl⟩

theorem onceOnly (u x ys t b r) (h : (b,r)∈answers u x ys t) :
    r.balance+r.applied=r.due ∧ r.applied+r.repeated=r.sent ∧
      (r.repeated=0 ↔ EventKeys.Unique (assigned (before ys t))) := by
  obtain ⟨_,_,_,j,rfl⟩ := (rights ..).mp h
  exact accounts _ _ _ _ j

end Dogma.Redress.Replacement.Repair.Pay
