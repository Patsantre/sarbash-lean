import Dogma.InjuryPosition



set_option autoImplicit false
namespace Dogma.Injury.Value.Repair
open Obligations.Damages (Trading)
open Position
inductive Ground where
  | contract (duty : Bond)
  | tort (actor victim : Person) (thing : Key)
  deriving DecidableEq, Repr
structure Asset where
  owner : Person
  liable : Person
  thing : Key
  coin : Key
  loss : Key
  happened : Moment
  valued : Moment
  whole : Nat
  left : Nat
  leaseRef : Option Bond
  deriving DecidableEq, Repr

def tied (a : Asset) : Ground → Bool
  | .contract b => b.debtor==a.liable && b.creditor==a.owner && b.object==.thing a.thing &&
      b.units==1 && b.conduct==.doAct && b.basis==.agreement && a.leaseRef==some b
  | .tort p q i => p==a.liable && q==a.owner && i==a.thing

inductive Purpose where
  | repair
  | proposed (necessary : Bool)
  | inKind
  | trading
  deriving DecidableEq, Repr
structure Action where
  event : Key
  document : Key
  loss : Key
  owner : Person
  thing : Key
  coin : Key
  scheduled : Moment
  known : Moment
  linked : Bool
  role : Purpose
  cost : Nat
  increase : Nat
  deriving DecidableEq, Repr

def phase (s : Moment) (e : Action) :=
  match e.role with
  | .proposed _ => s.earlier e.scheduled
  | .inKind => e.scheduled.through e.known && e.cost==0
  | .repair => e.scheduled.through e.known
  | .trading => e.scheduled.through e.known && e.increase==0

def valid (a : Asset) (s : Moment) (e : Action) :=
  e.loss==a.loss && e.owner==a.owner && e.thing==a.thing && e.coin==a.coin &&
  a.happened.through e.scheduled && a.happened.through e.known &&
  e.known.through s && phase s e

structure Book where
  spending : Nat
  restored : Nat
  overhead : Nat
  deriving DecidableEq, Repr

def step (e : Action) (b : Book) :=
  if !e.linked || e.role==Purpose.proposed false then b else
  match e.role with
  | .trading => {b with overhead:=b.overhead+e.cost}
  | _ => ⟨b.spending+e.cost,b.restored+e.increase,b.overhead⟩

def entries : List Action → Book
  | [] => ⟨0,0,0⟩
  | e::es => step e (entries es)

def usable (a : Asset) (s : Moment) (es : List Action) :=
  a.owner != a.liable && decide (a.left<a.whole) && a.happened.through a.valued &&
    a.valued.through s && Many.distinct (es.map Action.event) &&
    Many.distinct (es.map Action.document) && es.all (valid a s) &&
    decide (a.left+(entries es).restored≤a.whole)

def amount (a : Asset) (es : List Action) :=
  let b := entries es
  b.spending+(a.whole-(a.left+b.restored))

def review (a : Asset) (g : Ground) (s : Moment) (es : List Action) :=
  if tied a g && usable a s es then some (amount a es) else none

theorem accepted (a g s es n) : review a g s es=some n ↔
    tied a g=true ∧ a.owner≠a.liable ∧ a.left<a.whole ∧
    a.happened.through a.valued=true ∧ a.valued.through s=true ∧
    Many.Distinct (es.map Action.event) ∧ Many.Distinct (es.map Action.document) ∧
    (∀ e ∈ es, valid a s e=true) ∧ a.left+(entries es).restored≤a.whole ∧
    n+(a.left+(entries es).restored)=a.whole+(entries es).spending := by
  simp only [review,Defects.if_result,usable,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,
    decide_eq_true_eq,Many.distinct_iff,List.all_eq_true,amount,and_assoc]
  repeat' (apply and_congr_right;intro)
  rw [Option.some.injEq]
  omega

theorem contract (a b s es n) (h : review a (.contract b) s es=some n) :
    b.basis=.agreement ∧ a.leaseRef=some b ∧ b.object=.thing a.thing ∧
    b.debtor=a.liable ∧ b.creditor=a.owner := by
  have t := ((accepted ..).mp h).1
  simp only [tied,Bool.and_eq_true,beq_iff_eq,and_assoc] at t
  exact ⟨t.2.2.2.2.2.1,t.2.2.2.2.2.2,t.2.2.1,t.1,t.2.1⟩

theorem once (a g s es n) (h : review a g s es=some n) (e r : Action)
    (m : e ∈ es) (p : r ∈ es) (same : e.event=r.event) : e=r := by
  have u := ((accepted ..).mp h).2.2.2.2.2.1
  clear h
  induction es with
  | nil => contradiction
  | cons v vs ih =>
    cases u with
    | cons no tail =>
      rcases List.mem_cons.mp m with rfl|mm <;> rcases List.mem_cons.mp p with rfl|pp
      · rfl
      · exact False.elim (no (List.mem_map.mpr ⟨_,pp,same.symm⟩))
      · exact False.elim (no (List.mem_map.mpr ⟨_,mm,same⟩))
      · exact ih mm pp tail

theorem sameMeasure (a g k s es) (h : tied a g=true) (j : tied a k=true) :
    review a g s es=review a k s es := by simp [review,h,j]

theorem dual (e : Action) (es) (h : e.linked=true) :
    (entries ({e with role:=.repair}::es)).spending=(entries es).spending+e.cost ∧
    entries ({e with role:=.proposed true}::es)=entries ({e with role:=.repair}::es) ∧
    entries ({e with role:=.proposed false}::es)=entries es := by
  simp [entries,step,h]

theorem components (a g s es n) (h : review a g s es=some n) :
    n=(entries es).spending+(a.whole-(a.left+(entries es).restored)) ∧
    (n=(entries es).spending ↔ a.whole=a.left+(entries es).restored) := by
  obtain ⟨_,_,_,_,_,_,_,_,p,e⟩ := (accepted ..).mp h
  omega
end Dogma.Injury.Value.Repair
