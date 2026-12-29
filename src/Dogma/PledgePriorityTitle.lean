import Dogma.PledgeSharp
import Dogma.CessionBundle





set_option autoImplicit false

namespace Dogma.Personal.Transfer.Collateral.Priority
open Cession.Bundle



structure Target where
  debt : Key
  instrument : Key
  kind : Link
  provider : Person
  lot : Key
  deriving Repr, DecidableEq

structure File where
  base : Case
  paper : Satellite
  provider : Person
  lot : Key
  assigned : Option Nat
  pool : Nat

def File.target (f : File) : Target :=
  ⟨f.paper.primaryKey, f.paper.term.key, f.paper.kind, f.provider, f.lot⟩




def File.scope (f : File) : Scope :=
  ⟨⟨f.paper.term.key, f.paper.primaryKey, f.provider⟩, f.paper.amount.getD 0, f.assigned⟩

structure Position where
  title : Result
  share : Interest
  deriving Repr, DecidableEq




def verified (f : File) : Bool :=
  present f.base.payment.move f.paper && Cession.Bundle.take .together f.paper.term &&
  secures f.paper.kind &&
  decide (f.paper.kind = .guaranty → f.provider ≠ f.base.payment.primary.b.debtor) &&
  f.paper.term.key != f.paper.primaryKey &&
  f.base.payment.primary.terms.interestTerms != some f.paper.term.key &&
  f.paper.amount.isSome && !(f.paper.ended.any (·.through f.base.cut))

def Document (f : File) : Prop :=
  Attached f.base.payment.move f.paper ∧ Default .together f.paper.term ∧
  (f.paper.kind = .guaranty ∨ f.paper.kind = .collateral) ∧
  (f.paper.kind = .guaranty → f.provider ≠ f.base.payment.primary.b.debtor) ∧
  f.paper.term.key ≠ f.paper.primaryKey ∧
  f.base.payment.primary.terms.interestTerms ≠ some f.paper.term.key ∧
  (∃ n, f.paper.amount = some n) ∧
  (∀ t, f.paper.ended = some t → t.through f.base.cut = false)

theorem verified_iff (f : File) : verified f = true ↔ Document f := by
  by_cases k : f.paper.kind = .guaranty <;> cases e : f.paper.ended <;> cases a : f.paper.amount <;>
    simp [verified, Document, present_iff, take_iff, secures, e, a, Option.any,
      and_assoc, k]



def positions (f : File) : List Position :=
  match titleOf f.base with
  | none => []
  | some z =>
    if verified f && clause f.base .security == some true && other f.base f.scope then
      ((interests z f.scope).filter fun i => decide (0 < i.fresh)).map (Position.mk z)
    else []

def Acquired (f : File) (p : Position) : Prop :=
  titleOf f.base = some p.title ∧ Document f ∧
  clause f.base .security = some true ∧ other f.base f.scope = true ∧
  Covered p.title f.scope p.share ∧ 0 < p.share.fresh

theorem positions_iff (f : File) (p : Position) :
    p ∈ positions f ↔ Acquired f p := by
  obtain ⟨z, i⟩ := p
  cases h : titleOf f.base with
  | none => simp [positions, Acquired, h]
  | some u =>
    simp only [positions, h, Acquired, Option.some.injEq]
    split
    · rename_i c
      simp only [Bool.and_eq_true, verified_iff, beq_iff_eq] at c
      simp [List.mem_map, List.mem_filter, extent_iff, c.1.1, c.1.2, c.2]
      exact ⟨fun ⟨a,rfl⟩ => ⟨rfl,a⟩, fun ⟨rfl,a⟩ => ⟨a,rfl⟩⟩
    · rename_i c
      simp only [Bool.and_eq_true, verified_iff, beq_iff_eq] at c
      exact ⟨fun e => (List.not_mem_nil _ e).elim, fun ⟨_,d,s,o,_⟩ => (c ⟨⟨d,s⟩,o⟩).elim⟩

theorem balances {f : File} {p : Position} (h : p ∈ positions f) :
    p.title.successor.creditor = f.base.payment.i.surety ∧
    p.title.successor.units = f.base.payment.paid.attributed ∧
    p.title.held + p.title.successor.units = f.base.payment.primary.b.units ∧
    p.title.date = f.base.payment.move.date ∧
    p.share.old ≤ p.title.held ∧ 0 < p.share.fresh ∧
    p.share.fresh ≤ p.title.successor.units ∧
    p.share.old + p.share.fresh = f.scope.maximum := by
  obtain ⟨ht,_,_,_,⟨_,_,a,b,c,_⟩,d⟩ := (positions_iff ..).mp h
  have law := (Papers.convey_iff ..).mp ht
  obtain ⟨_,_,_,k,_,t,n,m,_⟩ := extent _ _ _ ((title ..).mpr law.2.2)
  exact ⟨k,n,m,t,a,d,b,c⟩



theorem pledge_iff (f : File) (p : Position) (_kind : f.paper.kind = .collateral)
    (v : Test) (n : Nat) :
    p ∈ positions f ↔
      Document f ∧ titleOf f.base = some p.title ∧ 0 < p.share.fresh ∧
        ∃ r ∈ quotes f.base f.scope v n, r.interest = p.share := by
  rw [positions_iff]
  constructor
  · rintro ⟨t,d,s,o,c,a⟩
    let r := distribute v p.title n p.share
    exact ⟨d,t,a,r,(quoted ..).mpr ⟨p.title,t,s,o,c,(distribution ..).mp rfl⟩,rfl⟩
  · rintro ⟨d,t,a,r,h,e⟩
    obtain ⟨z,u,s,o,c,_⟩ := (quoted ..).mp h
    rw [t] at u
    cases u
    exact ⟨t,d,s,o,e ▸ c,a⟩

end Dogma.Personal.Transfer.Collateral.Priority
