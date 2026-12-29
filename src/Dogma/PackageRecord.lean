import Dogma.ExchangeRatioRights
import Dogma.WholePrice
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4800
namespace Dogma.Exchange.Batch.Package
open ExchangeTime.Ratio



structure Contract where
  supply : Instalments.Case
  cash : Bond
  divisiblePrice : Bool
  conversion : Terms
  sequence : Sequence
  due : Moment
  rules : Rules := {}
  voluntaryPieces : List Key := []
  awaitWhole : Bool := false
  daily : List (Nat × Nat) := []
  deriving Repr, DecidableEq

def stated (o : Order) : Contract :=
  ⟨o.supply,o.cash,o.divisiblePrice,.agreed ⟨o.unitPrice,1⟩,o.sequence,o.due,o.rules,
    o.voluntaryPieces,o.awaitWhole,o.daily⟩



def details (c : Contract) : Order :=
  ⟨c.supply,c.cash,c.divisiblePrice,
    match c.conversion with
    | .agreed s => s.numerator
    | _ => 0,
    c.sequence,c.due,c.rules,c.voluntaryPieces,c.awaitWhole,c.daily⟩

theorem back (o) : details (stated o)=o := rfl

def quoted (c : Contract) :=
  let o := details c
  pair o.link && valid c.conversion o.lot.units o.cash.units &&
  o.lot.conduct == .doAct && o.cash.conduct == .doAct

def TermsOf (c : Contract) :=
  let o := details c
  Linked o.link ∧ Allocation c.conversion o.lot.units o.cash.units ∧
    o.lot.conduct=.doAct ∧ o.cash.conduct=.doAct

theorem quote_iff (c) : quoted c=true ↔ TermsOf c := by
  simp [quoted,TermsOf,pair_iff,valid_iff,and_assoc]

theorem oldPrice (o : Order) : quoted (stated o)=priced o := by
  apply Bool.eq_iff_iff.mpr
  rw [quote_iff,price_iff]
  change Linked o.link ∧ Allocation (.agreed ⟨o.unitPrice,1⟩) o.lot.units o.cash.units ∧
    o.lot.conduct=.doAct ∧ o.cash.conduct=.doAct ↔ Priced o
  simp only [Allocation,Priced,Nat.mul_one]
  constructor
  · rintro ⟨h,⟨q,_,p,_,n⟩,g,k⟩
    exact ⟨h,p,q,g,k,n⟩
  · rintro ⟨h,p,q,g,k,n⟩
    exact ⟨h,⟨q,n.symm ▸ Nat.mul_pos q p,p,by decide,n⟩,g,k⟩

def accepts (c : Contract) (xs : Entries) (t : Moment) :=
  let o := details c
  quoted c && Trace.ordered (seen xs t) && (seen xs t).all (atEntry o xs) &&
    withinDay o xs t && decide (volume o.lot t xs ≤ o.lot.units) &&
    decide (volume o.cash t xs ≤ o.cash.units)

def read (c : Contract) (xs : Entries) (t : Moment) :=
  let o := details c
  if accepts c xs t then some (Totals.mk (volume o.lot t xs) (volume o.cash t xs))
  else none

def Journal (c : Contract) (xs : Entries) (t : Moment) (z : Totals) :=
  let o := details c
  TermsOf c ∧ Trace.Admissible (seen xs t) ∧
  (∀ e ∈ xs, e.time.through t=true → ValidEntry o xs e) ∧ Daily o xs t ∧
  Received o.lot t xs z.taken ∧ Received o.cash t xs z.paid ∧
  z.taken ≤ o.lot.units ∧ z.paid ≤ o.cash.units

theorem read_iff (c xs t z) : read c xs t=some z ↔ Journal c xs t z := by
  have m : ((seen xs t).all (atEntry (details c) xs))=true ↔
      ∀ e ∈ xs, e.time.through t=true → ValidEntry (details c) xs e := by
    simp [seen,List.all_eq_true,List.mem_filter,and_imp,entry_iff]
  cases z with
  | mk n k =>
    simp only [read,Journal,←received_iff,ite_eq_right_iff]
    split
    · rename_i a
      simp only [accepts,Bool.and_eq_true,quote_iff,Trace.ordered_iff,m,calendar_iff,
        decide_eq_true_eq] at a
      obtain ⟨⟨⟨⟨⟨p,q⟩,v⟩,u⟩,r⟩,w⟩ := a
      simp only [Option.some.injEq,Totals.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩;exact ⟨p,q,v,u,rfl,rfl,r,w⟩
      · rintro ⟨_,_,_,_,rfl,rfl,_,_⟩;exact ⟨rfl,rfl⟩
    · rename_i a
      refine iff_of_false (by simp) ?_
      rintro ⟨p,q,v,u,rfl,rfl,r,w⟩
      exact a (by simp only [accepts,Bool.and_eq_true,quote_iff,Trace.ordered_iff,
        m,calendar_iff,decide_eq_true_eq];exact ⟨⟨⟨⟨⟨p,q⟩,v⟩,u⟩,r⟩,w⟩)

theorem oldRead (o xs t) : read (stated o) xs t=totals o xs t := by
  simp only [read,accepts,back,oldPrice,totals,supported]

end Dogma.Exchange.Batch.Package
