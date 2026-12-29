import Dogma.Unilateral



set_option autoImplicit false
namespace Dogma.Unilateral

inductive Scope where | quotation | gloss
  deriving DecidableEq, Repr

inductive Timing where
  | advance | onExit
  deriving DecidableEq, Repr

structure Fee where
  id : Key
  subject : Deal
  who : Person
  toWhom : Person
  kind : Act
  object : Object
  amount : Nat
  when : Timing
  deriving Repr, DecidableEq

def covered : Scope → Object → Bool
  | .gloss, _ => true
  | .quotation, .money _ => true
  | _, _ => false

theorem covered_iff (s : Scope) (o : Object) :
    covered s o = true ↔ s = .gloss ∨ ∃ c, o = .money c := by
  cases s <;> cases o <;> simp [covered]

def checkFee (v : Reading) (s : Scope) (q : Question) (f : Fee) :=
  has v q && q.c.first.commercialHere && q.c.second.commercialHere &&
  f.subject == q.c.deal && f.who == q.c.first.id && f.toWhom == q.c.second.id &&
  f.who != f.toWhom && f.kind == q.act && decide (0 < f.amount) && covered s f.object

def Admitted (v : Reading) (s : Scope) (q : Question) (f : Fee) :=
  (∃ g, Power v q g) ∧ q.c.first.commercialHere = true ∧ q.c.second.commercialHere = true ∧
  f.subject = q.c.deal ∧ f.who = q.c.first.id ∧ f.toWhom = q.c.second.id ∧ f.who ≠ f.toWhom ∧
  f.kind = q.act ∧ 0 < f.amount ∧ (s = .gloss ∨ ∃ c, f.object = .money c)

theorem fee_iff (v : Reading) (s : Scope) (q : Question) (f : Fee) :
    checkFee v s q f = true ↔ Admitted v s q f := by
  simp [checkFee,Admitted,power_iff,covered_iff,and_assoc]

def obligation (f : Fee) : Bond :=
  ⟨f.id,f.subject,f.id,.agreement,f.who,f.toWhom,.doAct,f.object,f.amount⟩

structure Statement where

  effective : Bool
  remaining : Nat
  returnedForReview : Nat
  deriving Repr, DecidableEq




def compute (t : Timing) (fee paid : Nat) : Statement :=
  let a := settle fee paid
  ⟨t == .onExit || a.openAmount == 0,a.openAmount,a.extra⟩

theorem statement_iff (t : Timing) (fee paid : Nat) (r : Statement) :
    compute t fee paid = r ↔
    (r.effective = true ↔ t = .onExit ∨ fee ≤ paid) ∧
    r.remaining = fee-paid ∧ r.returnedForReview = paid-fee := by
  obtain ⟨exit,rem,more⟩ := r
  simp [compute,settle]
  cases t <;> cases exit <;> simp <;> omega

structure AccountAt where
  notice : List (Item Notice)
  waitFor : Nat
  properLag : Bool
  paid : List (Item Delivery)
  day : Moment
  deriving Repr, DecidableEq

def charges (v : Reading) (s : Scope) (q : Question) (f : Fee) (d : AccountAt) : Option Statement :=
  if checkFee v s q f && Trace.ordered d.paid && Trace.ordered d.notice &&
     exercise v q d.notice d.waitFor d.properLag d.day then
    some (compute f.when f.amount (volume (obligation f) d.day d.paid))
  else none

theorem charges_iff (v : Reading) (s : Scope) (q : Question) (f : Fee)
    (d : AccountAt) (r : Statement) :
    charges v s q f d = some r ↔
    Admitted v s q f ∧ Trace.Admissible d.paid ∧ Trace.Admissible d.notice ∧
    d.properLag = true ∧
    (∃ e ∈ d.notice, e.deal = q.c.deal ∧ e.what = required q ∧
      (q.prior=false ∨ e.time.earlier d.day=true) ∧ (matures e.time d.waitFor).through d.day = true) ∧
    ∃ n, Received (obligation f) d.day d.paid n ∧
      (r.effective = true ↔ f.when = .onExit ∨ f.amount ≤ n) ∧
      r.remaining = f.amount-n ∧ r.returnedForReview = n-f.amount := by
  simp only [← received_iff,← statement_iff]
  have elim (x : Nat) (p : Nat → Prop) : (∃ y, x = y ∧ p y) ↔ p x :=
    ⟨fun ⟨_,h,k⟩ => h.symm ▸ k,fun h => ⟨_,rfl,h⟩⟩
  rw [elim]
  unfold charges
  split
  · next h =>
    simp only [Bool.and_eq_true,fee_iff,Trace.ordered_iff,exercise_iff] at h
    exact ⟨fun k => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2.2.1,h.2.2.2,Option.some.inj k⟩,
      fun ⟨_,_,_,_,_,k⟩ => congrArg some k⟩
  · next h =>
    simp only [Bool.and_eq_true,fee_iff,Trace.ordered_iff,exercise_iff] at h
    exact ⟨(fun k => by cases k),fun ⟨a,b,c,k,w,_⟩ =>
      False.elim (h ⟨⟨⟨a,b⟩,c⟩,a.1,k,w⟩)⟩

def monthly : Fee := ⟨3,7,10,20,.leave,.money 1,30,.onExit⟩
def inKind := {monthly with object:=.thing 17,amount:=1}
def item (n : Nat) (p : Person := 20) : Item Delivery :=
  ⟨8,7,⟨6,1⟩,⟨3,10,p,.money 1,n⟩⟩
def scenario : AccountAt := ⟨[sent],2,true,[item 10],⟨7,0⟩⟩

theorem subscription :
    checkFee .notAll .quotation lease monthly = true ∧
    checkFee .notAll .quotation lease inKind = false ∧
    checkFee .notAll .gloss lease inKind = true ∧
    checkFee .notAll .gloss (contract false true true false) monthly = false ∧
    checkFee .notAll .gloss (contract true true false false) monthly = false ∧
    checkFee .notAll .quotation lease {monthly with toWhom:=99} = false ∧
    charges .notAll .quotation lease monthly scenario = some ⟨true,20,0⟩ ∧
    charges .notAll .quotation lease {monthly with when:=.advance} scenario =
      some ⟨false,20,0⟩ ∧
    charges .notAll .quotation lease {monthly with when:=.advance}
      {scenario with paid:=[item 30]} = some ⟨true,0,0⟩ ∧
    charges .notAll .quotation lease monthly {scenario with paid:=[item 30 99]} =
      some ⟨true,30,0⟩ ∧
    charges .notAll .quotation lease monthly {scenario with day:=⟨6,3⟩} = none := by decide

end Dogma.Unilateral
