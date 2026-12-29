import Dogma.BackingEnd




set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Backing.Return.Mortgage
open Obligations.Security

structure Transaction where
  lane : Lane
  due : Nat
  refund : Moment
  asOf : Moment
  binding : Evidence

structure Form where
  named : Bond
  written : Bool
  required : Bool
  certified : Bool
  upTo : Nat
  deriving Repr, DecidableEq

def document (a : Form) : Paper :=
  ⟨a.named.key,.pledge,mortgageForm a.written a.required a.certified,some a.upTo,false,true⟩

def principal (x : Transaction) (b : Bool) :=
  position x.lane x.asOf b x.due x.refund

def support (v : Reading) (x : Transaction) (f : Form) (p : Debt) :=
  if f.named=x.lane.terms then some (available (adjust v p (document f)) p)
  else none

def answers (v : Reading) (x : Transaction) (f : Form) :=
  x.binding.options.map fun b =>
    (b,(principal x b).map (fun p => (p,support v x f p)))

def outcome (v : Reading) (x : Transaction) (f : Form) :=
  (answers v x f).map fun z => (z.1,z.2.map Prod.fst)

theorem protections (v x f) :
    outcome v x f = x.binding.options.map (fun b => (b,principal x b)) := by
  unfold outcome answers
  rw [List.map_map]
  congr 1
  funext b
  cases y : principal x b <;> simp [y]

theorem unchanged (v w x i j) : outcome v x i=outcome w x j := by
  rw [protections,protections]

theorem contract (v x f p) :
    (true,some p) ∈ outcome v x f ↔ x.binding.allows true=true ∧ Good x.lane x.asOf ∧
    p.id=x.lane.terms.key ∧ p.debtor=x.lane.terms.debtor ∧ p.creditor=x.lane.terms.creditor ∧
    p.basis=.contract ∧ p.balance+paid x.lane x.asOf=received x.lane x.asOf ∧
    p.due=min p.balance (x.due-paid x.lane x.asOf) := by
  rw [protections]
  have k0 : (true,some p) ∈ x.binding.options.map (fun b => (b,principal x b)) ↔
      x.binding.allows true=true ∧ principal x true=some p := by
    simp [List.mem_map,Evidence.option_iff]
    constructor
    · rintro ⟨b,a,rfl,z⟩;exact ⟨a,z⟩
    rintro ⟨a,y⟩;exact ⟨true,a,rfl,y⟩
  rw [k0]
  cases p with
  | mk k l r b n z le =>
    simp [List.mem_map,Evidence.option_iff,principal,position,bind,Option.bind_eq_some,result_iff]
    intro _
    constructor
    · rintro ⟨g,⟨h,y,w⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
      simp [w] at y
      exact ⟨h,rfl,rfl,rfl,rfl,y,rfl⟩
    rintro ⟨h,rfl,rfl,rfl,rfl,y,rfl⟩
    exact ⟨⟨n,0⟩,by simp [h,y]⟩

theorem mortgage (v x f p n) (k : 0<n) :
    (true,some (p,some n)) ∈ answers v x f ↔
    (true,some p) ∈ outcome v x f ∧ f.named=x.lane.terms ∧ f.written=true ∧
    (f.required=true → f.certified=true) ∧ min f.upTo p.due=n := by
  have w : (true,some (p,some n)) ∈ answers v x f ↔
      (true,some p) ∈ outcome v x f ∧ support v x f p=some n := by
    rw [protections]
    simp [answers,Option.map_eq_some',and_assoc]
    constructor
    · rintro ⟨_,h,rfl,_,o,rfl,r⟩;exact ⟨⟨true,h,rfl,o⟩,r⟩
    rintro ⟨⟨_,h,rfl,o⟩,r⟩;exact ⟨true,h,rfl,p,o,rfl,r⟩
  rw [w]
  apply and_congr_right
  intro q
  obtain ⟨_,_,a,_,_,b,_⟩ := (contract ..).mp q
  by_cases m : f.named=x.lane.terms
  · have y := p.withinBalance
    have bound : min (min p.balance f.upTo) p.due=min f.upTo p.due := by
      rw [Nat.min_assoc]
      exact Nat.min_eq_right (Nat.le_trans (Nat.min_le_right ..) y)
    by_cases z : min p.balance f.upTo=0 <;> cases u : f.written <;> cases j : f.required <;> cases o : f.certified <;>
      simp [support,m,adjust,document,mortgageForm,b,available,earmarked,Instrument.backing,
        Instrument.recognizes,a,u,j,o,z,bound,Ne.symm (Nat.ne_of_gt k)] <;>
      omega
  simp [support,m]

theorem invalid (v x f p) (q : f.named=x.lane.terms)
    (h : f.written=false ∨ (f.required=true ∧ f.certified=false)) :
    support v x f p=some 0 := by
  rcases h with h|⟨h,k⟩ <;> cases v <;> cases a : p.basis <;>
    simp_all [support,adjust,document,available,earmarked,Instrument.backing,
      Instrument.recognizes,mortgageForm]
end Dogma.Backing.Return.Mortgage
