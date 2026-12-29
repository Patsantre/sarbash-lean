import Dogma.Reserve
import Dogma.BoundChoice



set_option autoImplicit false
namespace Dogma.Reserve

def beforeEnd (t : Moment) (endAt : Option Moment) :=
  match endAt with
  | none => t
  | some u => if u.earlier t then u else t

theorem earlier (t u) : (beforeEnd t u).through t=true ∧
    ∀ s, u=some s → (beforeEnd t u).through s=true := by
  cases u with
  | none => simp [beforeEnd,Moment.through_iff]
  | some v =>
    unfold beforeEnd
    by_cases q : v.earlier t=true <;> simp [q,Moment.through_iff] <;>
      simp only [Moment.before_iff] at q <;> omega

inductive Redirect where | none | unknown | agreed (toDebt : Key) (x : Claim) (born : Moment)
  deriving DecidableEq

def other (s : Pact) (c : Redirect) (t : Moment) (left : Nat) : Option Nat :=
  match c with
  | .none => some 0
  | .unknown => if left=0 then some 0 else none
  | .agreed id d b =>
    if id != s.debt && matchClaim {s with debt:=id} d && b.through t then
      some (min left d.amount)
    else none

theorem other_iff (s t id d b left n) :
    other s (.agreed id d b) t left=some n ↔
    id≠s.debt ∧ matchClaim {s with debt:=id} d=true ∧ b.through t=true ∧ min left d.amount=n := by
  simp [other,Bool.and_eq_true,and_assoc]

structure Account where
  used : Nat
  toOther : Nat
  held : Nat
  back : Nat
  closed : Bool
  deriving DecidableEq, Repr


def laterPart (d : Claim) :=
  match d.basis with
  | .scheduledPayment n => n
  | _ => 0

def close (x : File) (t : Moment) (u : Option Moment) (z : Nat) :=
  (u.any fun a => a.through t) ||
  (x.pact.untilDay.earlier t && !occurs x.pact x.funding x.trigger t) ||
  (decide (0<z) && z==x.due.amount && laterPart x.due==0)
theorem close_iff (x t u z) :
    close x t u z=true ↔ (∃ a, u=some a ∧ a.through t=true) ∨
      x.pact.untilDay.earlier t=true ∧ occurs x.pact x.funding x.trigger t=false ∨
      0<z ∧ z=x.due.amount ∧ laterPart x.due=0 := by
  cases u <;> simp [close,Option.any,Bool.and_eq_true,or_assoc,and_assoc]

def allocate (s : Pact) (t : Moment) (z left : Nat) (ends : Bool) (r : Redirect) :=
  if ends then (other s r t left).map fun n => Account.mk z n 0 (left-n) true
  else some (Account.mk z 0 left 0 false)
theorem other_bound (s r t left k) (ok : other s r t left=some k) : k≤left := by
  cases r with
  | none => simp [other] at ok; omega
  | unknown => unfold other at ok; split at ok <;> simp_all
  | agreed id d b => have h := (other_iff ..).mp ok; omega

theorem balance (s t z n e r a) (ok : allocate s t z n e r=some a) :
    a.used=z ∧ a.toOther+a.held+a.back=n ∧
    (e=true → a.held=0) ∧ (e=false → a.back=0) := by
  cases e with
  | false => simp [allocate] at ok; subst a; simp
  | true =>
    simp [allocate,Option.map_eq_some'] at ok
    obtain ⟨k,p,rfl⟩ := ok
    have h := other_bound _ _ _ _ _ p
    simp; omega



def atClose (r : Reading) (x : File) (m : Moment) (z : Nat) :=
  if 0<z ∧ z=x.due.amount ∧ laterPart x.due=0 then
    beforeEnd m (some (if r=.automatic then x.trigger.atTime else
      (x.instruction.map Order.atTime).getD m))
  else if x.pact.untilDay.earlier m && !occurs x.pact x.funding x.trigger m
       then x.pact.untilDay else m

theorem no_future (r x m z) : (atClose r x m z).through m=true := by
  unfold atClose
  split
  · exact (earlier ..).1
  · split
    · rename_i h; have p := (Bool.and_eq_true _ _).mp h
      have e := (Moment.before_iff ..).mp p.1
      simp [Moment.through_iff]; omega
    · simp [Moment.through_iff]

def related (x : File) :=
  x.due.id==x.pact.debt && x.due.debtor==x.pact.giver && x.due.creditor==x.pact.holder
def applicable (x : File) (c : Redirect) :=
  related x && (matchClaim x.pact x.due || c==Redirect.none)
def settle (r v x t u c) :=
  let m := beforeEnd t u
  let k := draw r v x m
  if given x.pact x.funding m && applicable x c then
    allocate x.pact (atClose r x m k) k (x.funding.sent-k) (close x t u k) c
  else none

theorem settlement_iff (r v x t u c a) :
    let m := beforeEnd t u
    let k := draw r v x m
    settle r v x t u c=some a ↔
      given x.pact x.funding m=true ∧ x.due.id=x.pact.debt ∧
      x.due.debtor=x.pact.giver ∧ x.due.creditor=x.pact.holder ∧
      (matchClaim x.pact x.due=true ∨ c=.none) ∧
      allocate x.pact (atClose r x m k) k (x.funding.sent-k) (close x t u k) c=some a := by
  have q (b : Bool) (z : Option Account) :
      (if b then z else none)=some a ↔ b=true ∧ z=some a := by cases b <;> simp
  simp only [settle,q]
  simp only [applicable,related,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,and_assoc]

theorem closedUnused (r v x t u)
    (deposit : given x.pact x.funding (beforeEnd t u)=true)
    (who : related x=true) (different : matchClaim x.pact x.due=false)
    (ended : close x t u 0=true) :
    settle r v x t u .none=some ⟨0,0,0,x.funding.sent,true⟩ ∧
    ∀ c, c≠.none → settle r v x t u c=none := by
  have zero : draw r v x (beforeEnd t u)=0 := by simp [draw,covered,different]
  constructor
  · simp [settle,deposit,applicable,who,zero,ended,allocate,other]
  · intro c h
    simp [settle,deposit,applicable,who,different,h]

theorem no_repeat (r v x t u c a) (ok : settle r v x t u c=some a) :
    a.used=draw r v x (beforeEnd t u) ∧
    a.used+a.toOther+a.held+a.back=x.funding.sent ∧ a.used≤x.due.amount := by
  unfold settle at ok
  dsimp only at ok
  split at ok
  · obtain ⟨q,p,_,_⟩ := balance _ _ _ _ _ _ _ ok
    refine ⟨q,?_⟩
    cases w : covered r v x (beforeEnd t u) <;> simp [draw,w] at q p <;> omega
  · contradiction

theorem returned (r v x t u a) (ok : settle r v x t u .none=some a)
    (endNow : close x t u (draw r v x (beforeEnd t u))=true) :
    a.used+a.back=x.funding.sent ∧ a.toOther=0 ∧ a.held=0 := by
  have q := no_repeat _ _ _ _ _ _ _ ok
  simp [settle,endNow,allocate,other] at ok
  obtain ⟨_,rfl⟩ := ok
  simp at q ⊢; omega





structure View where
  linked : Bool
  fund : Account
  present : Nat
  future : Nat
  deriving Repr, DecidableEq

def observe (r v) (x : File) (t : Moment) (u : Option Moment) :=
  let m := beforeEnd t u
  if given x.pact x.funding m then
    let z := draw r v x m
    let a := close x t u z
    let rest := x.funding.sent-z
    some (View.mk (related x) ⟨z,0,if a then 0 else rest,if a then rest else 0,a⟩
      (x.due.amount-z) (laterPart x.due))
  else none

def paidBack (s : Pact) (due t : Moment) (n : Nat) (f : Wire) :=
  if f.deal=s.deal ∧ f.payer=s.holder ∧ f.payee=s.giver ∧
     f.asset=s.asset ∧ f.time.inside due t=true then min n f.sent else 0
theorem received (s d t n f k) (pos : 0<k) :
    paidBack s d t n f=k ↔ f.deal=s.deal ∧ f.payer=s.holder ∧ f.payee=s.giver ∧
      f.asset=s.asset ∧ d.through f.time=true ∧ f.time.through t=true ∧ min n f.sent=k := by
  unfold paidBack
  simp only [Moment.inside,Bool.and_eq_true]
  constructor
  · intro h
    split at h
    · rename_i j
      exact ⟨j.1,j.2.1,j.2.2.1,j.2.2.2.1,j.2.2.2.2.1,j.2.2.2.2.2,h⟩
    · omega
  · rintro ⟨a,b,c,g,h,i,j⟩
    simp [a,b,c,g,h,i,j]
end Dogma.Reserve
