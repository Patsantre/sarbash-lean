import Dogma.InKindNextBalance



set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000
namespace Dogma.Assumption.Takeover.InKindNext.Opening
open Secondary Secondary.Means.Instant Offset

def letters (f : File) : Docket :=
  {f.book with entries := [], bank := noAccount f.cut}

def compatible (f : File) (e : Register.Event) : Bool :=
  let rows := Register.through f.book.entries f.cut
  fresh f.mail e.uid && actFresh f.mail rows e &&
    e.time != f.first.time &&
    f.mail.answer.all (fun r => r.time != e.time && r.what.received != some e.time) &&
    !(f.book.papers e.uid).any (fun p => p.time.through f.cut)

def regular (f : File) :=
  f.complete == .yes && f.book.facts.right == .yes && matchesCase f &&
    (Register.through f.book.entries f.cut).all (compatible f)

def Admitted (f : File) (n : Nat) :=
  Chain f.agreement f.book f.cut ∧ Takeover.Order.Applies f.sources f.book f.cut ∧
  f.complete = .yes ∧ f.book.facts.right = .yes ∧ Address f ∧
  (∀ e ∈ Register.through f.book.entries f.cut, compatible f e = true) ∧
  HearingAt (letters f) f.cut n

def examine (f : File) :=
  if belongs f.agreement f.book f.cut then
    some (Takeover.Order.screen f.sources f.book f.cut
      (if regular f then hear (letters f) f.cut else none))
  else none

theorem examine_iff (f n) : examine f = some (.ordinary (some n)) ↔ Admitted f n := by
  have g : regular f = true ↔ f.complete = .yes ∧ f.book.facts.right = .yes ∧ Address f ∧
     (∀ e ∈ Register.through f.book.entries f.cut, compatible f e = true) := by
    simp [regular,address_iff,List.all_eq_true,and_assoc]
  have h : (if regular f then hear (letters f) f.cut else none) = some n ↔
      regular f = true ∧ HearingAt (letters f) f.cut n := by
    cases e : regular f <;> simp [e,hear_iff]
  cases k : belongs f.agreement f.book f.cut <;>
    simp [examine,Admitted,←linked,k,Takeover.Order.procedure,h,g,and_assoc]

def useAt (f : File) (w : World) (t : Moment) :=
  Quota.account f.view.quota f.view.law f.book t w

def BookAt (f : File) (w : World) (t : Moment) (s : Register.Ledger) :=
  Trace.Admissible (Register.through f.book.entries t) ∧
    Quota.Follows f.view.quota f.view.law f.book w {} (Register.through f.book.entries t) s

theorem at_iff (f w t s) : useAt f w t = some s ↔ BookAt f w t s :=
  Quota.account_iff ..

abbrev main (f : File) := f.book.facts.principal
abbrev cross (f : File) := f.book.facts.opposite

def ordered (f : File) (a b : Register.Ledger) :=
  decide (b.money (main f).b.key ≥ a.money (main f).b.key ∧
          b.offset (main f).b.key ≥ a.offset (main f).b.key ∧
          b.money (cross f).b.key ≥ a.money (cross f).b.key ∧
          b.offset (cross f).b.key ≥ a.offset (cross f).b.key)

def Flow (f : File) (a b : Register.Ledger) :=
  a.money (main f).b.key ≤ b.money (main f).b.key ∧
  a.offset (main f).b.key ≤ b.offset (main f).b.key ∧
  a.money (cross f).b.key ≤ b.money (cross f).b.key ∧
  a.offset (cross f).b.key ≤ b.offset (cross f).b.key

theorem flow_iff (f a b) : ordered f a b = true ↔ Flow f a b := by
  simp [ordered,Flow]

def stock (f : File) (s : Register.Ledger) := Register.room s (main f)
def reduction (f : File) (a b : Register.Ledger) :=
  Register.used b (main f).b.key - Register.used a (main f).b.key

def free (f : File) (w : World) (b : Register.Ledger) :=
  Quota.availableNow f.view.quota f.view.repeatRule f.view.law f.book.facts f.cut b w

structure Finding where
  first : Accounted
  last : Accounted
  later : Nat
  refused : Nat
  available : Nat
  eligible : Form
  deriving Repr, DecidableEq

def describe (f : File) (w : World) (n : Nat) (a b : Register.Ledger) : Finding :=
  ⟨observed f.book.facts a, observed f.book.facts b, reduction f a b, n, free f w b,
    amounts f.view.treatment (stock f a) n (reduction f a b) (free f w b) 0 f.book.relation.bound⟩

inductive Reply where
  | spent
  | tooMuch (remaining : Nat)
  | amount (data : Finding)
  deriving Repr, DecidableEq

def heard (f : File) : Option Nat :=
  match examine f with
  | some (.ordinary (some n)) => some n
  | _ => none

theorem heard_iff (f n) : heard f = some n ↔ Admitted f n := by
  rw [←examine_iff]
  cases k : examine f with
  | none => simp [heard,k]
  | some d =>
    cases d with
    | ordinary r => cases r <;> simp [heard,k]
    | special _ _ => simp [heard,k]
    | unresolved _ => simp [heard,k]

def grade (f : File) (w : World) (n : Nat) (a b : Register.Ledger) : Option Reply :=
  if stock f a = 0 then some .spent else
  if stock f a < f.first.what.amount then some (.tooMuch (stock f a)) else
  if stock f a < n then none else some (.amount (describe f w n a b))

def accepted (f : File) (w : World) (a b : Register.Ledger) :=
  (worlds f.book.facts).any (fun u => u == w) && ordered f a b

theorem accepted_iff (f w a b) : accepted f w a b = true ↔ Fits f.book.facts w ∧ Flow f a b := by
  simp [accepted,List.any_eq_true,worlds_iff,flow_iff]

def assess (f : File) (w : World) : Option Reply := do
  let n ← heard f
  let a ← useAt f w f.first.time
  let b ← useAt f w f.cut
  if accepted f w a b then grade f w n a b else none

def Basis (f : File) (w : World) (n : Nat) (a b : Register.Ledger) :=
  Admitted f n ∧ BookAt f w f.first.time a ∧ BookAt f w f.cut b ∧ Fits f.book.facts w ∧ Flow f a b

theorem assess_iff (f w r) : assess f w = some r ↔
    ∃ n a b, Basis f w n a b ∧ grade f w n a b = some r := by
  have h (a b n) : (if accepted f w a b then grade f w n a b else none) = some r ↔
      accepted f w a b = true ∧ grade f w n a b = some r := by
    cases e : accepted f w a b <;> simp [e]
  simp only [assess,bind,Option.bind_eq_some,h,accepted_iff,heard_iff,at_iff,Basis,and_assoc]
  simp [and_assoc]

end Dogma.Assumption.Takeover.InKindNext.Opening
