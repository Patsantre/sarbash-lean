import Dogma.GuaranteeTailChoice
import Dogma.GuaranteeOriginal
set_option autoImplicit false
namespace Dogma.Guarantee.Settlement.Tail
open Guarantee.Call Guarantee.Ledger
def pay (p : File) (f : Request) (e : Item Payment) (t : Moment) (data : Feed)
    (a : Aspect → Bool) (ks : List Key) (m : Nat) :=
  match compute data e.time.day p.original.quantity ks m with
  | .unique _ => run p f e t (Samples.completed data e.time.day) a
  | _ => .error .noCalculation

def Legal (p : File) (f : Request) (e : Item Payment) (t : Moment) (data : Feed)
    (a : Aspect → Bool) (ks : List Key) (m : Nat) (z : Figures) :=
  range data e.time.day p.original.quantity ks m ∧
  transfer p f e t=true ∧ issuedFor p f=true ∧ p.original.issued.day ≤ p.original.last ∧
  f.subject=p.original.object ∧ (ordinary p f a && Unified.monetary p.original.object)=true ∧
  ∃ n, Determined data e.time.day p.original.quantity n ∧
    Unified.withInspection (view p n) f e t=some z

theorem payment (p f e t data a ks m z) :
    pay p f e t data a ks m=.ok z ↔ Legal p f e t data a ks m z := by
  have ok : pay p f e t data a ks m=.ok z ↔
      (∃ n, compute data e.time.day p.original.quantity ks m=.unique n) ∧
      run p f e t (Samples.completed data e.time.day) a=.ok z := by
    unfold pay
    cases compute data e.time.day p.original.quantity ks m <;> simp
  rw [ok,run_iff]
  constructor
  · rintro ⟨⟨n,h⟩,a₁,a₂,a₃,a₄,a₅,k,w,r⟩
    obtain ⟨c,b⟩ := (computes ..).mp h
    rw [Samples.canonical _ _ _ _ b] at w
    cases w
    exact ⟨c,a₁,a₂,a₃,a₄,a₅,n,b,r⟩
  · rintro ⟨c,a₁,a₂,a₃,a₄,a₅,n,b,r⟩
    exact ⟨⟨n,(computes ..).mpr ⟨c,b⟩⟩,a₁,a₂,a₃,a₄,a₅,n,Samples.canonical _ _ _ _ b,r⟩

def account (p : File) (f : Request) (e : Item Payment) (t : Moment) (data : Feed)
    (a : Aspect → Bool) (ks : List Key) (m : Nat) :=
  ((report p f e t data a).1,compute data e.time.day p.original.quantity ks m,
    pay p f e t data a ks m)

theorem actual (p f e t data a ks m) :
    (account p f e t data a ks m).1=some e ↔ transfer p f e t=true :=
  receipt p f e t data a

theorem retained (p f e t data a ks m z) (h : run p f e t data a=.ok z) :
    pay p f e t data a ks m=.ok z := by
  obtain ⟨b,c,d,g,i,n,u,w⟩ := (run_iff ..).mp h
  exact (payment ..).mpr ⟨.inl ⟨n,(calculates ..).mp u⟩,b,c,d,g,i,n,sound u,w⟩

theorem compatible (p : File) (f : Request) (e : Item Payment) (t data a ks m z)
    (h : Samples.covered data e.time.day ks m p.original.quantity=true) :
    pay p f e t data a ks m=.ok z ↔ Samples.pay p f e t data a ks m=.ok z := by
  rw [payment,Samples.payment]
  simp [Legal,Samples.Legal,range,h]

end Dogma.Guarantee.Settlement.Tail
