import Dogma.Knowledge




set_option autoImplicit false
namespace Dogma.Repeat

inductive Trigger where | dispatch | delivery
  deriving Repr, DecidableEq
inductive Test where | literal | unaware | causal
  deriving Repr, DecidableEq

structure Reading where
  trigger : Trigger
  test : Test
  deriving Repr, DecidableEq




structure File where
  sent : Evidence
  timelySend : Evidence
  delivered : Evidence
  timelyDelivery : Evidence
  otherKnowledge : Evidence
  avertible : Evidence
  noRetention : Evidence
  deriving Repr, DecidableEq

structure Facts where
  sent : Bool
  timelySend : Bool
  delivered : Bool
  timelyDelivery : Bool
  otherKnowledge : Bool
  avertible : Bool
  noRetention : Bool
  deriving Repr, DecidableEq



def Extends (d : File) (w : Facts) : Prop :=
  d.sent.allows w.sent = true ∧ d.timelySend.allows w.timelySend = true ∧
  d.delivered.allows w.delivered = true ∧
  d.timelyDelivery.allows w.timelyDelivery = true ∧
  d.otherKnowledge.allows w.otherKnowledge = true ∧
  d.avertible.allows w.avertible = true ∧ d.noRetention.allows w.noRetention = true ∧
  (w.timelySend = true → w.sent = true) ∧
  (w.delivered = true → w.sent = true) ∧
  (w.timelyDelivery = true → w.delivered = true)

def enumerate (d : File) : List Facts :=
  d.sent.options.bind fun s =>
  d.timelySend.options.bind fun t =>
  d.delivered.options.bind fun r =>
  d.timelyDelivery.options.bind fun m =>
  d.otherKnowledge.options.bind fun k =>
  d.avertible.options.bind fun a =>
  d.noRetention.options.map fun n => ⟨s,t,r,m,k,a,n⟩

def worlds (d : File) : List Facts :=
  (enumerate d).filter fun w =>
    (!w.timelySend || w.sent) && (!w.delivered || w.sent) &&
    (!w.timelyDelivery || w.delivered)

private theorem memAppend {α : Type} (z : α) (xs ys : List α) :
    z ∈ xs ++ ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,or_assoc]

private theorem memBind {α β : Type} {xs : List α} {f : α → List β} {z : β} :
    z ∈ xs.bind f ↔ ∃ x ∈ xs, z ∈ f x := by
  induction xs with
  | nil => simp [List.bind]
  | cons x xs ih =>
    change z ∈ f x ++ xs.bind f ↔ _
    rw [memAppend,ih]
    simp [List.mem_cons,or_and_right,exists_or]

theorem enumerate_iff (d : File) (w : Facts) :
    w ∈ enumerate d ↔
    d.sent.allows w.sent = true ∧ d.timelySend.allows w.timelySend = true ∧
    d.delivered.allows w.delivered = true ∧
    d.timelyDelivery.allows w.timelyDelivery = true ∧
    d.otherKnowledge.allows w.otherKnowledge = true ∧
    d.avertible.allows w.avertible = true ∧ d.noRetention.allows w.noRetention = true := by
  simp only [enumerate,memBind,List.mem_map,Evidence.option_iff]
  constructor
  · rintro ⟨s,hs,t,ht,r,hr,m,hm,k,hk,a,ha,n,hn,rfl⟩
    exact ⟨hs,ht,hr,hm,hk,ha,hn⟩
  · rintro ⟨hs,ht,hr,hm,hk,ha,hn⟩
    exact ⟨_,hs,_,ht,_,hr,_,hm,_,hk,_,ha,_,hn,rfl⟩

private theorem impl (b c : Bool) :
    (!b || c) = true ↔ (b = true → c = true) := by cases b <;> cases c <;> decide

theorem worlds_iff (d : File) (w : Facts) : w ∈ worlds d ↔ Extends d w := by
  simp only [worlds,List.mem_filter,enumerate_iff,Bool.and_eq_true,impl,Extends,and_assoc]



structure Rights where
  refund : Bool
  regress : Bool
  deriving Repr, DecidableEq

def decideRights (r : Reading) (w : Facts) : Rights :=
  let fulfilled := match r.trigger with
    | .dispatch => w.timelySend
    | .delivery => w.timelyDelivery
  let ignorant := !(w.delivered || w.otherKnowledge)
  let further := match r.test with
    | .literal => true
    | .unaware => ignorant
    | .causal => ignorant && w.avertible
  ⟨w.noRetention, w.noRetention && !fulfilled && further⟩




def MayClaim (r : Reading) (w : Facts) (p : Rights) : Prop :=
  (p.refund = true ↔ w.noRetention = true) ∧
  (p.regress = true ↔
   w.noRetention = true ∧
   (match r.trigger with
    | .dispatch => w.timelySend = false
    | .delivery => w.timelyDelivery = false) ∧
   (match r.test with
    | .literal => True
    | .unaware => w.delivered = false ∧ w.otherKnowledge = false
    | .causal => w.delivered = false ∧ w.otherKnowledge = false ∧ w.avertible = true))

theorem rights_iff (r : Reading) (w : Facts) (p : Rights) :
    decideRights r w = p ↔ MayClaim r w p := by
  obtain ⟨i,j⟩ := r
  obtain ⟨x,y⟩ := p
  cases i <;> cases j <;>
    simp only [decideRights, MayClaim, Rights.mk.injEq] <;>
    apply and_congr <;> rw [eq_comm,Bool.eq_iff_iff] <;>
    simp [Bool.or_eq_false_iff, and_assoc]

def alternatives (r : Reading) (d : File) := (worlds d).map (decideRights r)

theorem alternatives_iff (r : Reading) (d : File) (p : Rights) :
    p ∈ alternatives r d ↔ ∃ w, Extends d w ∧ MayClaim r w p := by
  simp only [alternatives,List.mem_map,worlds_iff,rights_iff]

def assessment (r : Reading) (d : File) :=
  Evidence.conclude (alternatives r d) Rights.regress

theorem regress_possible (r : Reading) (d : File) (b : Bool) :
    (assessment r d).allows b = true ↔
      ∃ p, (∃ w, Extends d w ∧ MayClaim r w p) ∧ p.regress = b := by
  simp only [assessment, Evidence.conclude_iff,alternatives_iff]


theorem pair_consistent (r : Reading) (d : File) (p : Rights)
    (h : p ∈ alternatives r d) (regress : p.regress = true) : p.refund = true := by
  obtain ⟨w,_,direct,via⟩ := (alternatives_iff r d p).mp h
  exact direct.mpr (via.mp regress).1

end Dogma.Repeat
