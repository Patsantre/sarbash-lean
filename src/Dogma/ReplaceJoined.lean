import Dogma.ReplaceOther
import Dogma.ReplaceFreight
import Dogma.EventKeys



set_option autoImplicit false
namespace Dogma.Injury.Replace.Other.Together
abbrev Deliveries := List (Item Delivery)

def ledger (f : File) (xs : Deliveries) : Units.File :=
  ⟨f.contract,xs,f.valuation,f.valuation⟩

def bill (f : File) (xs : Deliveries) (i : Index) (n : Nat) : Report :=
  ⟨0,f.contract.duty.units-Units.credit (ledger f xs),0,n,some i⟩

def review (v : Units.Charges) (f : File) (xs : Deliveries) (r qs a) :=
  if EventKeys.disjoint xs f.paid then
    (Units.amount v (ledger f xs) r qs a).filterMap fun row =>
      (balanceOf f (bill f xs row.1 row.2)).map (fun b => (row.1,row.2,b))
  else []

theorem computed (v f xs r qs a i n b) :
    (i,n,b) ∈ review v f xs r qs a ↔
      (∀ x ∈ xs, ∀ p ∈ f.paid, x.uid≠p.uid) ∧
      (i,n) ∈ Units.amount v (ledger f xs) r qs a ∧
      balanceOf f (bill f xs i n)=some b := by
  rw [review,Price.on,EventKeys.disjoint_iff]
  apply and_congr_right;intro _
  simp only [Forfeit.mapped,Option.map_eq_some',Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_,_⟩,h,_,u,rfl,rfl,rfl⟩
    exact ⟨h,u⟩
  rintro ⟨h,u⟩
  exact ⟨_,h,_,u,rfl,rfl,rfl⟩

theorem conservation (v f xs r qs a i n b) (h : (i,n,b) ∈ review v f xs r qs a) :
    f.incident.debt=f.contract.duty ∧
    (∃ k, Received f.contract.duty f.contract.stopped xs k ∧ k<f.contract.duty.units ∧
       n=Units.basis v f.contract.each (f.contract.duty.units-k) i a) ∧
    (∀ p, ¬ (Qualifies (price f (bill f xs i n)) p ∧
      Qualifies (Redress.newDuty f.incident f.loss) p)) ∧
    (∃ x y, Received (price f (bill f xs i n)) f.seen f.paid x ∧
      Received (Redress.newDuty f.incident f.loss) f.seen f.paid y ∧
      b.difference.openAmount=n-x ∧ b.more.openAmount=f.loss.units-y ∧
      b.difference.credited+b.more.credited+b.difference.openAmount+b.more.openAmount=
        n+f.loss.units) := by
  obtain ⟨_,u,d⟩ := (computed ..).mp h
  obtain ⟨z,m,t,e⟩ := (Units.supports ..).mp u
  obtain ⟨_,_,l,_⟩ := Units.alone _ _ _ _ _ _ m t
  obtain ⟨_,_,_,lt,_⟩ := (Units.selected ..).mp m
  obtain ⟨_,g,_⟩ := (entries ..).mp d
  have tie := ((other ..).mp g).1
  simp only [belongs,Bool.and_eq_true,beq_iff_eq,and_assoc] at tie
  rw [l] at e
  exact ⟨tie.2.1,⟨Units.credit (ledger f xs),(received_iff ..).mp rfl,lt,e.symm⟩,
    fun p => onePayment _ _ _ p d,remains _ _ _ d⟩
end Dogma.Injury.Replace.Other.Together
