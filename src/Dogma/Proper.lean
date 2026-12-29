import Dogma.Costs



set_option autoImplicit false
namespace Dogma.Proper
open Quality Rank

def assess (c : Pact) (due : Moment) (rules : List Standard.Rule)
    (v : Standard.Reading) (e : Event) (later : List (Item Delivery)) (cut : Moment) :=
  let q := inspect v ⟨c.junior,due,rules⟩ e
  (q,if e.received then distribute c e.act later cut else none)

theorem coherent (c : Pact) (due : Moment) (rules : List Standard.Rule)
    (v : Standard.Reading) (e : Event) (later : List (Item Delivery)) (cut : Moment)
    (s : State) :
    (assess c due rules v e later cut).1.finished = true ∧
    (assess c due rules v e later cut).2 = some s ↔
    Exact v ⟨c.junior,due,rules⟩ e ∧ e.received = true ∧ Law c e.act later cut s := by
  simp only [assess,complete_iff]
  by_cases h : e.received = true <;> simp [h,distribute_iff]

def bank (pos : Nat) (ok : Bool) :=
  assess pact ⟨5,pos⟩ [⟨.term,7⟩] .alternative ⟨received,7,ok⟩ [fstTransfer] ⟨5,2⟩

theorem one_payment :
    (bank 1 true).1.time = true ∧ (bank 0 true).1.time = false ∧
    (bank 1 true).1.quantity = false ∧
    (bank 1 true).2 = some ⟨10,18,48,12⟩ ∧ (bank 0 true).2 = (bank 1 true).2 ∧
    (bank 1 false).2 = none ∧
    (assess {pact with junior:={pact.junior with units:=40}} ⟨5,1⟩ [⟨.term,7⟩]
      .alternative ⟨received,7,true⟩ [fstTransfer] ⟨5,2⟩).1.finished = true ∧
    (assess {pact with junior:={pact.junior with units:=40}} ⟨5,1⟩ [⟨.term,7⟩]
      .alternative ⟨received,7,true⟩ [fstTransfer] ⟨5,2⟩).2 = some ⟨0,18,48,12⟩ := by decide



def twoBanks (high p1 p2 x1 x2 : Nat) :=
  simultaneous high ((Split.priority 15).owed p1) ((Split.priority 10).owed p2) x1 x2

theorem twoBanks_iff (high p1 p2 x1 x2 rest outstanding : Nat)
    (h : 15 ≤ p1) (k : 10 ≤ p2) :
    twoBanks high p1 p2 x1 x2 = some (rest,outstanding) ↔
    25 ≤ high ∧ x1 ≤ 15 ∧ x2 ≤ 10 ∧ rest+x1+x2 = high ∧
      outstanding = 15-x1+(10-x2) := by
  simp only [twoBanks,simultaneous_iff,Split.owed, Nat.min_eq_left h,Nat.min_eq_left k]

end Dogma.Proper
