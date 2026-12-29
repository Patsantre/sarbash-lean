import Dogma.LiveDuty
import Dogma.PairPublic

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Repeat.Consult
open Life Life.Ledger Mixed Revision Integrated Common

def Together (i : Integrated.Request) (v : Policy) (f : Pair.Case) (a b : Common.History) :=
  ∃ z, Integrated.Recorded i z ∧ z.passes v = true ∧
    Pair.From z (Pair.attach f f.first) a ∧ Pair.From z (Pair.attach f f.second) b ∧
    f.first.source ≠ f.second.source ∧ before a.e.second b.e.second = true

theorem paired_iff (i v f d) : Public.paired i v f = some d ↔
    Together i v f d.a d.b ∧ d.both = Pair.joined f d.a d.b := by
  rw [Public.paired,Pair.examine_iff]
  constructor
  · rintro ⟨z,l,k,p,q,e,h,g⟩
    exact ⟨⟨z,l,k,p,q,e,h⟩,g⟩
  · rintro ⟨⟨z,l,k,p,q,e,h⟩,g⟩
    exact ⟨z,l,k,p,q,e,h,g⟩

theorem failure (i v f) : Public.paired i v f = none ↔
    ∀ a b, ¬ Together i v f a b := by
  constructor
  · intro h a b ok
    have m := (paired_iff i v f ⟨a,b,Pair.joined f a b⟩).mpr ⟨ok,rfl⟩
    rw [h] at m; cases m
  · intro h
    cases e : Public.paired i v f with
    | none => rfl
    | some d => exact False.elim (h _ _ ((paired_iff ..).mp e).1)

theorem row_iff (i v f x y) :
    (∃ d, Public.paired i v f = some d ∧ (x,y) ∈ d.both) ↔
    ∃ a b, Together i v f a b ∧ Pair.Fits f a b x y := by
  constructor
  · rintro ⟨d,q,g⟩
    obtain ⟨ok,k⟩ := (paired_iff ..).mp q
    exact ⟨_,_,ok,(Pair.joined_iff ..).mp (k ▸ g)⟩
  · rintro ⟨a,b,h,g⟩
    exact ⟨⟨a,b,Pair.joined f a b⟩,(paired_iff ..).mpr ⟨h,rfl⟩,(Pair.joined_iff ..).mpr g⟩

theorem empty_iff (i v f) :
    (∃ d, Public.paired i v f = some d ∧ d.both = []) ↔
    ∃ a b, Together i v f a b ∧ ∀ x y, ¬ Pair.Fits f a b x y := by
  constructor
  · rintro ⟨d,q,g⟩
    obtain ⟨ok,k⟩ := (paired_iff ..).mp q
    refine ⟨_,_,ok,?_⟩
    intro x y p
    have m := (Pair.joined_iff ..).mpr p
    rw [←k,g] at m; cases m
  · rintro ⟨a,b,h,g⟩
    refine ⟨⟨a,b,[]⟩,(paired_iff ..).mpr ⟨h,?_⟩,rfl⟩
    cases k : Pair.joined f a b with
    | nil => rfl
    | cons p ps =>
      exact False.elim (g p.1 p.2 ((Pair.joined_iff ..).mp (by rw [k]; exact List.mem_cons_self ..)))

theorem ordered {i v f d} (h : Public.paired i v f = some d) :
    d.a.e.obligation = d.b.e.obligation ∧ d.a.e.claim.source ≠ d.b.e.claim.source ∧
    d.a.e.claim.holder = d.b.e.claim.holder ∧ d.a.e.claim.debtor = d.b.e.claim.debtor ∧
    d.a.e.second.debt = d.b.e.second.debt ∧ before d.a.e.second d.b.e.second = true := by
  obtain ⟨a,b,c,e,t,_⟩ := Pair.oneDuty _ _ _ _ h
  obtain ⟨_,_,_,_,_,_,g⟩ := ((paired_iff ..).mp h).1
  exact ⟨a,b,c,e,t,g⟩

end Dogma.Repeat.Consult
