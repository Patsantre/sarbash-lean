import Dogma.ReleaseAcceptance
import Dogma.SubstituteCases
set_option autoImplicit false
namespace Dogma.Redress.Release
open Nature
structure Refusal where
  deal : Deal
  forKey : Key
  byWhom : Person
  toWhom : Person
  received : Moment
  delay : Bool
  lossByDelay : Bool
  deriving Repr, DecidableEq

def effective (s : Suit) (t : Moment) (x : Refusal) :=
  x.deal==s.obligation.deal && x.forKey==s.obligation.key && x.byWhom==s.obligation.creditor &&
    x.toWhom==s.obligation.debtor && s.due.earlier x.received && x.received.through t &&
    x.delay && x.lossByDelay && alive s x.received

theorem refusal_iff (s t x) : effective s t x=true ↔
    x.deal=s.obligation.deal ∧ x.forKey=s.obligation.key ∧ x.byWhom=s.obligation.creditor ∧
    x.toWhom=s.obligation.debtor ∧ s.due.earlier x.received=true ∧ x.received.through t=true ∧
    x.delay=true ∧ x.lossByDelay=true ∧
    (∀ d, s.completed=some d → x.received.earlier d=true) ∧
    ∀ d, s.closed=some d → x.received.earlier d=true := by
  simp [effective,alive_iff,and_assoc]

def substitute (b : Bond) (t : Moment) (q : Key) (x : Substitute.Episode) :=
  x.terms.intent==Substitute.Purpose.substitute && x.terms.asset==Object.money q &&
    Substitute.ends b x t

theorem alternative_iff (b t q x) : substitute b t q x=true ↔
    x.terms.intent=.substitute ∧ x.terms.asset=.money q ∧
    Substitute.Mutual b x.terms t ∧ Substitute.Given b x t := by
  cases h : x.terms.intent <;> simp [substitute,Substitute.ends_iff,Substitute.End,h,and_assoc]

def inLieu (s : Suit) (cut : Moment) (q : Key) (x : Substitute.Episode) :=
  substitute s.obligation cut q x && alive s x.terms.atTime && alive s x.sending.time &&
    (!x.terms.title || x.entry.any (fun a => alive s a.whenAt))
theorem inLieu_iff (s t q x) : inLieu s t q x=true ↔
    substitute s.obligation t q x=true ∧ alive s x.terms.atTime=true ∧
    alive s x.sending.time=true ∧
    (x.terms.title=false ∨ ∃ e, x.entry=some e ∧ alive s e.whenAt=true) := by
  cases h : x.entry <;> simp [inLieu,h,Option.any,and_assoc]
theorem beforeDone (s t q x done) (h : inLieu s t q x=true) (c : s.completed=some done) :
    x.sending.time.earlier done=true := by
  exact ((alive_iff ..).mp ((inLieu_iff ..).mp h).2.2.1).1 _ c



def agreed (s : Suit) (t : Moment) (x : Substitute.Episode) :=
  match x.terms.asset with
  | .money q => inLieu s t q x
  | _ => false

theorem agreed_iff (s t x) : agreed s t x=true ↔ ∃ q, inLieu s t q x=true := by
  cases a : x.terms.asset <;> simp [agreed,inLieu,substitute,a,and_assoc]

def paidAt (x : Substitute.Episode) :=
  match x.entry with
  | some z => if x.terms.title && x.sending.time.earlier z.whenAt then z.whenAt else x.sending.time
  | none => x.sending.time

def refusedAt (s : Suit) (t : Moment) (r : Option Refusal) :=
  (r.filter (effective s t)).map Refusal.received

def accordAt (s : Suit) (t : Moment) (x : Option Substitute.Episode) :=
  (x.filter (agreed s t)).map paidAt

theorem refusal_date (s t r m) : refusedAt s t r=some m ↔
    ∃ a, r=some a ∧ effective s t a=true ∧ a.received=m := by
  cases r with
  | none => simp [refusedAt,Option.filter]
  | some a => cases h : effective s t a <;> simp [refusedAt,Option.filter,h]

theorem accord_date (s t x m) : accordAt s t x=some m ↔
    ∃ a, x=some a ∧ (∃ q, inLieu s t q a=true) ∧ paidAt a=m := by
  simp only [← agreed_iff]
  cases x with
  | none => simp [accordAt,Option.filter]
  | some a => cases h : agreed s t a <;> simp [accordAt,Option.filter,h]

inductive Cause where | refusal | fee | simultaneous deriving DecidableEq,Repr
def earliest (r b : Option Moment) : Option (Cause × Moment) :=
  match r,b with
  | some a, some u =>
    if a=u then some (.simultaneous,a)
    else if a.earlier u then some (.refusal,a)
    else some (.fee,u)
  | some a, none => some (.refusal,a)
  | none, some u => some (.fee,u)
  | none, none => none

def reasonAt (s : Suit) (t : Moment) (r : Option Refusal) (x : Option Substitute.Episode) :=
  earliest (refusedAt s t r) (accordAt s t x)

theorem firstFee (m n : Moment) (h : n.earlier m=true) :
    earliest (some m) (some n)=some (.fee,n) := by
  have a : m≠n := by intro e; subst m; simp [Moment.earlier] at h
  have b : m.earlier n≠true := by
    intro p
    simp only [Moment.before_iff] at h p
    omega
  simp [earliest,a,b]



inductive Link where | either | concurrent deriving DecidableEq, Repr
def ceased (v : Link) (s : Suit) (t : Moment) (r : Option Refusal) (x : Option Substitute.Episode) :=
  match v with
  | .either => r.any (effective s t) || x.any (agreed s t)
  | .concurrent => (reasonAt s t r x).any (fun z : Cause × Moment => z.fst == Cause.simultaneous)

theorem each (s t r x) : ceased .either s t r x=true ↔
    (∃ a, r=some a ∧ effective s t a=true) ∨
    ∃ y, x=some y ∧ ∃ q, inLieu s t q y=true := by
  cases r <;> cases x <;> simp [ceased,Option.any,agreed_iff]

theorem reason_iff (s t r x) : (reasonAt s t r x).isSome=true ↔ ceased .either s t r x=true := by
  have bound (a b : Option Moment) :
      (earliest a b).isSome=true ↔ (∃ u, a=some u) ∨ (∃ u, b=some u) := by
    cases a <;> cases b <;> simp [earliest]
    split
    · rfl
    · split <;> rfl
  simp only [reasonAt,bound,refusal_date,accord_date,each]
  constructor
  · rintro (⟨_,a,l,g,_⟩|⟨_,a,l,g,_⟩)
    · exact Or.inl ⟨a,l,g⟩
    · exact Or.inr ⟨a,l,g⟩
  · rintro (⟨a,l,g⟩|⟨a,l,g⟩)
    · exact Or.inl ⟨_,a,l,g,rfl⟩
    · exact Or.inr ⟨_,a,l,g,rfl⟩

theorem concurrent_iff (s t r x) : ceased .concurrent s t r x=true ↔
    ∃ u, refusedAt s t r=some u ∧ accordAt s t x=some u := by
  unfold ceased reasonAt
  cases refusedAt s t r <;> cases accordAt s t x <;> simp [earliest,Option.any]
  rename_i m n
  by_cases h : m=n
  · simp [h]
  · cases k : m.earlier n <;> simp [h,Ne.symm h,k]

inductive Inference where | indication | automatic deriving DecidableEq, Repr
def coverEnds (i : Inference) (replacement established : Bool) :=
  established || (replacement && i==Inference.automatic)




def coverReading (i : Inference) (replacement established : Bool) :=
  (replacement,coverEnds i replacement established)

theorem indication (replacement established) :
    coverReading .indication replacement established=(replacement,established) ∧
    coverReading .automatic replacement established=(replacement,established || replacement) := by
  cases replacement <;> cases established <;> decide

def after (s : Suit) (t : Moment) (r : Option Refusal) (x : Option Substitute.Episode)
    (money : Evidence) (replaced : Bool) : Evidence :=
  Evidence.conclude money.options fun satisfaction =>
    !ceased .either s t r x && !satisfaction && !replaced && alive s t

theorem cannot (s t r x w other) (a : ceased .either s t r x=true) :
    (after s t r x w other).allows true=false := by
  cases w <;> simp [after,a,Evidence.conclude,Evidence.options,Evidence.allows]

theorem still (s t r x w other) :
    (after s t r x w other).allows true=true ↔
      w.allows false=true ∧ ceased .either s t r x=false ∧ other=false ∧ alive s t=true := by
  simp only [after,Evidence.conclude_iff,Evidence.option_iff,Bool.and_eq_true,
    Bool.not_eq_true',and_assoc]
  constructor
  · rintro ⟨_,a,z,rfl,k,u⟩; exact ⟨a,z,k,u⟩
  · rintro ⟨a,z,k,u⟩; exact ⟨false,a,z,rfl,k,u⟩



def replacementCheck (i : Inference) (replaced refusal : Bool) (s : Suit)
    (t : Moment) (covered : Evidence) :=
  let z := coverReading i replaced refusal
  (z.1,after s t none none covered z.2)

theorem coverProof (s t r k money) :
    replacementCheck .indication r k s t money=(r,after s t none none money k) := by
  simp [replacementCheck,(indication r k).1]



def refundable (s : Suit) (price : Bond) (t : Moment) (r : Refusal)
    (basis : Bool) (es : List (Item Delivery)) :=
  if effective s t r && basis && Exchange.pair ⟨price,s.obligation,true⟩ && Trace.ordered es
  then min price.units (volume price r.received es) else 0

theorem prepayment (s b t r basis es n) (h : 0<n) :
    refundable s b t r basis es=n ↔ effective s t r=true ∧ basis=true ∧
    Exchange.Linked ⟨b,s.obligation,true⟩ ∧ Trace.Admissible es ∧
    min b.units (volume b r.received es)=n := by
  simp only [refundable,Bool.and_eq_true,Exchange.pair_iff,Trace.ordered_iff]
  split
  · rename_i q
    simp only [Bool.and_eq_true,Exchange.pair_iff,Trace.ordered_iff] at q
    exact ⟨fun u => ⟨q.1.1.1,q.1.1.2,q.1.2,q.2,u⟩,fun w => w.2.2.2.2⟩
  · rename_i q
    simp only [Bool.and_eq_true,Exchange.pair_iff,Trace.ordered_iff] at q
    exact ⟨fun u => by omega,fun ⟨a,b',c,d,_⟩ => False.elim (q ⟨⟨⟨a,b'⟩,c⟩,d⟩)⟩
end Dogma.Redress.Release
