import Dogma.PledgeCorporation



set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Company.Joint
open Obligations.StatutoryDebt
open Denial Promise

def valid (i : Input) (x : Record) (t : Moment) (o : Outcome Person) :=
  decide (scope i x) && i.offer.isNone && o.stage==.passed &&
  o.effective==some (clock x.occurred) && decide (1<o.holders.length) &&
  o.holders.all fun h => h.liability==.unlimited && allowed i (atChange x h.person) t

def proper (i : Input) (x : Record) (t : Moment) (o : Outcome Person) :=
  scope i x ∧ i.offer=none ∧ o.stage=.passed ∧ o.effective=some (clock x.occurred) ∧
  1<o.holders.length ∧ ∀ h∈o.holders, h.liability=.unlimited ∧ Ready i (atChange x h.person) t

theorem conditions (i x t o) : valid i x t o=true ↔ proper i x t o := by
  cases h : i.offer <;> simp [valid,proper,h,List.all_eq_true,and_assoc,allowed_iff]

def review (i : Input) (x : Record) (t : Moment) :=
  (caseAt i x t).toOption.bind fun o =>
    if valid i x t o then some (o.holders,Inheritance.own i.file i.data t) else none

theorem basis (i x t hs y) : review i x t=some (hs,y) ↔
    ∃ o, caseAt i x t=.ok o ∧ proper i x t o ∧ o.holders=hs ∧ Inheritance.own i.file i.data t=y := by
  cases h : caseAt i x t with
  | error e => simp [review,h,Except.toOption]
  | ok o => cases q : valid i x t o <;> simp [review,h,Except.toOption,←conditions,q,and_assoc]

theorem sameDemand (i x t hs y) (ok : review i x t=some (hs,y)) (a : Holder Person) (m : a∈hs) :
    a.liability=.unlimited ∧
    Ready i (atChange x a.person) t ∧
    demand .ordinary (current (Inheritance.before i.file i.data t) (atChange x a.person))=y := by
  obtain ⟨o,_,⟨_,_,_,_,_,each⟩,rfl,rfl⟩ := (basis ..).mp ok
  obtain ⟨noCap,r⟩ := each _ m
  exact ⟨noCap,r,(survives _ _ t r.2.1 r.2.2.1).2⟩

theorem single (i x t hs y a b) (h : review i x t=some (hs,y)) (j : review i a t=some b) :
    y=b.2 := by
  obtain ⟨_,_,_,_,rfl⟩ := (basis ..).mp h
  cases b
  exact ((basis ..).mp j).choose_spec.2.2.2
end Dogma.Personal.Transfer.Collateral.Damage.Current.Company.Joint
