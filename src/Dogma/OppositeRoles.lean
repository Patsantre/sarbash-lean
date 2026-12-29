import Dogma.OffsetReversion


set_option autoImplicit false
namespace Dogma.Plural.Against

def opposing (a : Case) :=
  Passive.ready a.loan && a.loan.file.group.payers.member a.via &&
  a.price.b.key != a.loan.file.key && decide (0 < a.price.b.units) &&
  Offset.reciprocal (main a).b a.price.b

theorem opposing_iff (a : Case) : opposing a = true ↔
    Passive.Ready a.loan ∧ a.via ∈ a.loan.file.group.payers.ids ∧
    a.price.b.key ≠ a.loan.file.key ∧ 0 < a.price.b.units ∧
    a.price.b.debtor = a.loan.file.group.holders.one ∧ a.price.b.creditor = a.via := by
  simp [opposing,Passive.ready_iff,Parties.member_iff,Offset.reciprocal,main,File.route,
    and_assoc,eq_comm (a:=a.via),eq_comm (a:=a.loan.file.group.holders.one),and_left_comm,and_comm]

theorem alwaysTwo (v : View) (a : Case) (t : Moment) (xs : List Passive.Step) (z : Accounts)
    (h : ledger v a t xs = some z) (positive : 0 < z.used) : opposing a = true := by
  obtain ⟨_,diff,_,ok,_,rfl⟩ := (ledger_iff ..).mp h
  obtain ⟨ent,_,_,size,_,_⟩ := (used_iff v (net a t xs) t _ _).mp ⟨rfl,positive⟩
  have who := ((entitled_iff ..).mp ent).2.1
  have whereTo : reverse a=true := direction v (net a t xs) t ent
  rw [opposing_iff]
  have pos := Nat.lt_of_lt_of_le positive size
  change 0 < a.price.b.units - feePaid a t xs at pos
  exact ⟨ok,who,diff,by omega,by simpa [reverse] using whereTo⟩

open Trials
theorem differentConsequences :
    let c := work 800
    let currency := {c with price:={c.price with b:={c.price.b with object:=.money 2}}}
    let noReceipt := change c {c.said.what with received:=none}
    let sameKey := {c with price:={c.price with b:={c.price.b with key:=7}}}
    opposing c = true ∧ result c = some (400,0,800,0) ∧
    opposing currency = true ∧ stopped currency ∧
    opposing noReceipt = true ∧ stopped noReceipt ∧
    opposing sameKey = false ∧ result sameKey = none ∧
    opposing {c with via:=13} = false ∧
    opposing {c with price:={c.price with b:={c.price.b with creditor:=11}}} = false := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Against
