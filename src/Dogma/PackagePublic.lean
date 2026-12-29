import Dogma.PackageRemaining
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4800
namespace Dogma.Exchange.Batch.Package
open ExchangeTime.Ratio

inductive Decision where
  | missingDistribution
  | inconsistentPrice
  | unsupported
  | history
  | calculated (z : Totals) (value : Value) (suspend abandon : Range)
  deriving Repr, DecidableEq



def inspect (c : Contract) (xs : Entries) (t : Moment) (v : Reading) :=
  if c.conversion=.unknown then Decision.missingDistribution
  else if !valid c.conversion (size c) (price c) then .inconsistentPrice
  else if !quoted c || !divisible (details c) then .unsupported
  else match read c xs t with
    | none => .history
    | some z => .calculated z (sums c z)
      (available c z t v .suspend) (available c z t v .abandon)

theorem recognized {c xs t z} (h : Journal c xs t z) :
    c.conversion≠.unknown ∧ valid c.conversion (size c) (price c)=true ∧ quoted c=true := by
  have a := allocated h
  refine ⟨?_,(valid_iff ..).mpr a,(quote_iff ..).mpr h.1⟩
  intro f
  rw [f] at a
  exact a.2.2

theorem inspect_iff (c xs t v z y r s) :
    inspect c xs t v=.calculated z y r s ↔
      Journal c xs t z ∧ divisible (details c)=true ∧
      y.bought=⟨bought c z.paid,countBy c⟩ ∧ y.acceptedPrice=⟨dueFor c z.taken,scale c⟩ ∧
      y.unpaidAccepted=⟨dueFor c z.taken-z.paid*scale c,scale c⟩ ∧
      y.missingPrice=⟨min (unearned c z) (balance c z),scale c⟩ ∧
      available c z t v .suspend=r ∧ available c z t v .abandon=s := by
  constructor
  · intro h
    unfold inspect at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    next good =>
      have div : divisible (details c)=true := by
        cases g : divisible (details c) <;> simp [g] at good ⊢
      cases eq : read c xs t with
      | none => rw [eq] at h;cases h
      | some u =>
        rw [eq] at h
        cases h
        have ok := (read_iff ..).mp eq
        obtain ⟨a,b,d,e⟩ := (value_iff ok _).mp rfl
        exact ⟨ok,div,a,b,d,e,rfl,rfl⟩
  · rintro ⟨ok,g,a,b,d,e,rfl,rfl⟩
    obtain ⟨p,q,k⟩ := recognized ok
    have u := (value_iff ok _).mpr ⟨a,b,d,e⟩
    simp [inspect,p,q,k,g,(read_iff ..).mpr ok,u]




theorem fullPrice (c xs t z n) (a : Journal c xs t z)
    (d : divisible (details c)=true) (all : z.taken=size c) :
    court .accepted c {} xs t {} (priceClaim (details c) n)=some .pass ↔
      0<n ∧ c.due.earlier t=true ∧ z.paid+n≤price c := by
  have qty : z.taken=(details c).lot.units := all
  rw [seller _ _ _ _ _ a d,ready_iff]
  have endPrice : dueFor c z.taken=price c*scale c := by
    rw [all];exact face _ _ _ (allocated a)
  rw [endPrice,cancelScale _ _ _ (denominators a).1]
  simp only [qty,or_true,and_true];rfl

theorem fullGoods (c xs t z n) (a : Journal c xs t z)
    (d : divisible (details c)=true) (all : z.paid=price c) :
    court .accepted c {} xs t {} (goodsClaim (details c) n)=some .pass ↔
      0<n ∧ c.due.earlier t=true ∧ z.taken+n≤size c := by
  have qty : z.paid=(details c).cash.units := all
  have amt : 0<(details c).cash.units := (allocated a).2.1
  have endGoods : bought c z.paid=size c*countBy c := by
    rw [all];exact face _ _ _ ((reverse_iff ..).mpr (allocated a))
  rw [buyer _ _ _ _ _ a d,endGoods,cancelScale _ _ _ (denominators a).2]
  simp only [input,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,amt,
    qty,or_true,true_and,and_true]
  rfl

end Dogma.Exchange.Batch.Package
