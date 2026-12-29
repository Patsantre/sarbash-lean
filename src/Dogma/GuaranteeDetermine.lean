import Dogma.GuaranteeSamples
import Dogma.GuaranteeSettle
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Guarantee.Settlement.Samples

inductive Answer where
  | outside
  | different
  | unique (n : Nat)
  deriving DecidableEq, Repr

def trial (f : Feed) (d : Nat) (q : Price) (n : Nat) (u : Input) :=
  amount (fill f u d) d q == n

theorem enough (f d ks m q n) (h : covered f d ks m q=true) :
    each m ks (trial f d q n)=true ↔ Determined f d q n := by
  constructor
  · intro a u
    rw [← sameAmount f d ks m q h u]
    exact (beq_iff_eq ..).mp (takeOne m ks _ a u)
  · intro b
    exact allInputs _ _ _ (fun u => (beq_iff_eq ..).mpr (b u))

def first (f : Feed) (d : Nat) (q : Price) := amount (fill f (fun _ => 0) d) d q
def answer (f d ks m q) :=
  if covered f d ks m q then
    if each m ks (trial f d q (first f d q)) then Answer.unique (first f d q) else .different
  else .outside

theorem unique_iff (f d ks m q n) :
    answer f d ks m q=.unique n ↔ covered f d ks m q=true ∧ Determined f d q n := by
  cases h : covered f d ks m q with
  | false => simp [answer,h]
  | true =>
    cases z : each m ks (trial f d q (first f d q)) with
    | true =>
      have a := (enough f d ks m q _ h).mp z
      simp only [answer,h,z,if_true,Answer.unique.injEq,true_and]
      exact ⟨fun r => r ▸ a,fun b => certain a b⟩
    | false =>
      have bad : ¬Determined f d q n := by
        intro b
        have e : first f d q=n := b (fun _ => 0)
        rw [e,(enough f d ks m q _ h).mpr b] at z
        contradiction
      simp [answer,h,z,bad]

theorem different_iff (f d ks m q) :
    answer f d ks m q=.different ↔ covered f d ks m q=true ∧
    ∃ u v, amount (fill f u d) d q≠amount (fill f v d) d q := by
  rw [← undecided_iff]
  cases h : covered f d ks m q with
  | false => simp [answer,h]
  | true =>
    have e : Determined f d q (first f d q) ↔ ∃ n, Determined f d q n := by
      constructor
      · exact fun a => ⟨_,a⟩
      · rintro ⟨n,b⟩
        rw [show first f d q=n from b (fun _ => 0)]
        exact b
    simp [answer,h,enough f d ks m q _ h,e]



def completed (f : Feed) (d : Nat) : Feed := fun k _ => some (fill f (fun _ => 0) d k)
theorem canonical (f d q n) (h : Determined f d q n) :
    resolve (completed f d) d q=some n := by
  apply retains
  exact (total (fill f (fun _ => 0) d) d q).trans (congrArg some (h (fun _ => 0)))

open Guarantee.Call Guarantee.Ledger
def pay (p : File) (f : Request) (e : Item Payment) (t : Moment) (data : Feed)
    (a : Aspect → Bool) (ks : List Key) (m : Nat) :=
  match answer data e.time.day ks m p.original.quantity with
  | .unique _ => run p f e t (completed data e.time.day) a
  | _ => .error .noCalculation

def Legal (p : File) (f : Request) (e : Item Payment) (t : Moment) (data : Feed)
    (a : Aspect → Bool) (ks : List Key) (m : Nat) (z : Figures) :=
  covered data e.time.day ks m p.original.quantity=true ∧
  transfer p f e t=true ∧ issuedFor p f=true ∧ p.original.issued.day ≤ p.original.last ∧
  f.subject=p.original.object ∧ (ordinary p f a && Unified.monetary p.original.object)=true ∧
  ∃ n, Determined data e.time.day p.original.quantity n ∧
    Unified.withInspection (view p n) f e t=some z

theorem payment (p f e t data a ks m z) :
    pay p f e t data a ks m=.ok z ↔ Legal p f e t data a ks m z := by
  have ok : pay p f e t data a ks m=.ok z ↔
      (∃ n, answer data e.time.day ks m p.original.quantity=.unique n) ∧
      run p f e t (completed data e.time.day) a=.ok z := by
    unfold pay
    cases answer data e.time.day ks m p.original.quantity <;> simp
  rw [ok,run_iff]
  constructor
  · rintro ⟨⟨n,h⟩,a₁,a₂,a₃,a₄,a₅,k,w,r⟩
    obtain ⟨c,b⟩ := (unique_iff ..).mp h
    rw [canonical _ _ _ _ b] at w
    cases w
    exact ⟨c,a₁,a₂,a₃,a₄,a₅,n,b,r⟩
  · rintro ⟨c,a₁,a₂,a₃,a₄,a₅,n,b,r⟩
    exact ⟨⟨n,(unique_iff ..).mpr ⟨c,b⟩⟩,a₁,a₂,a₃,a₄,a₅,n,canonical _ _ _ _ b,r⟩
end Dogma.Guarantee.Settlement.Samples
