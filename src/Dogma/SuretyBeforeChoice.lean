import Dogma.SuretyQualityPrice



set_option autoImplicit false
namespace Dogma.Personal.SuretyQuality.BeforeChoice
open RightBeforeSurety Promise Plea

def recorded (f : Input) (l : Lot) :=
  let s := f.sale.record.terms
  Sale.admitted (Bargain.skeleton f.sale) && Bargain.attached f.sale &&
  decide (s.concluded.day ≤ f.sale.supplyDay ∧ f.sale.supplyDay < f.sale.dueDay) &&
  f.cut.through f.sale.record.atTime && s.concluded.earlier l.offer.act.time &&
  l.offer.act.time.through f.sale.record.atTime && l.offer.act.uid != s.origin &&
  (report f l).partiesObject && decide (l.offer.act.what.units ≤ f.sale.quantity) &&
  l.units.length == l.offer.act.what.units &&
  (tape f).filter (item f).direct == batch l &&
  (tape f).all (fun e => e.time.through f.sale.record.atTime &&
    (e == l.offer.act || (e.uid != l.offer.act.uid && (cash f).direct e))) &&
  s.concluded.through (limit f l) &&
  decide (volume (cash f) f.sale.record.atTime (tape f) ≤ s.price)

theorem splitRecord (f l) : linked f l=true ↔ recorded f l=true ∧ remedies f l=true := by
  cases e : remedies f l <;> simp only [linked,recorded,e,
    Bool.and_true,Bool.and_false,Bool.false_and,Bool.false_eq_true,and_false,and_true]

def noRepair (l : Lot) :=
  l.choice.isNone && l.offer.received && decide (0<faults l) &&
  l.units.all (·.afterWork.isNone)

def usable (f : Input) (l : Lot) :=
  recorded f l && (remedies f l || noRepair l) && valid f &&
  f.sale.quantity==RightBeforeSurety.price f &&
  l.offer.act.time.through (limit f l) && l.offer.place==l.site

def price (f : Input) (l : Lot) (s : Settlement) (c : Cover) (n : Nat) :=
  if usable f l && decide (n ≤ availablePrice f l s) then claim f c n else none

theorem newCases (f l) :
    usable f l=true ∧ admitted f l=false ↔
      recorded f l=true ∧ valid f=true ∧ f.sale.quantity=RightBeforeSurety.price f ∧
      l.offer.act.time.through (limit f l)=true ∧ l.offer.place=l.site ∧
      l.choice=none ∧ l.offer.received=true ∧ 0<faults l ∧ ∀ u∈l.units, u.afterWork=none := by
  have missing {α : Type} (r : Option α) : r.isNone=true ↔ r=none := by cases r <;> simp
  have no : noRepair l=true → remedies f l=false := by
    simp [noRepair,missing,and_assoc]
    rintro a b c _
    simp [remedies,a,b,Nat.ne_of_gt c]
  have notAdmitted : admitted f l=false ↔ ¬admitted f l=true := by cases admitted f l <;> simp
  rw [notAdmitted]
  simp only [usable,admitted,Bool.and_eq_true,Bool.or_eq_true,splitRecord,beq_iff_eq]
  have eq : noRepair l=true ↔ l.choice=none ∧ l.offer.received=true ∧
      0<faults l ∧ ∀ u∈l.units, u.afterWork=none := by
    simp [noRepair,List.all_eq_true,missing,and_assoc]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨r,u⟩,v⟩,b⟩,c⟩,d⟩,bad⟩
    rcases u with u|u
    · exact (bad ⟨⟨⟨⟨⟨r,u⟩,v⟩,b⟩,c⟩,d⟩).elim
    · exact ⟨r,v,b,c,d,eq.mp u⟩
  · rintro ⟨r,v,b,c,d,u⟩
    refine ⟨⟨⟨⟨⟨⟨r,Or.inr (eq.mpr u)⟩,v⟩,b⟩,c⟩,d⟩,?_⟩
    simp [no (eq.mpr u)]

theorem allowed (f l s c n q) :
    price f l s c n=some q ↔ usable f l=true ∧ n≤availablePrice f l s ∧
      RightBeforeSurety.Ground f n ∧ separate f c ∧ Coverage f c n ∧ Room c n ∧ q=address f c n := by
  cases x : usable f l <;> by_cases y : n≤availablePrice f l s <;>
    simp [price,x,y,claim_iff]

theorem retains (f l s c n) (h : linked f l=true) :
    price f l s c n=priceClaim f l s c n := by
  obtain ⟨r,b⟩ := (splitRecord ..).mp h
  have u : usable f l=admitted f l := by simp [usable,admitted,r,b,h]
  cases a : claim f c n with
  | none => simp [price,priceClaim,a]
  | some q =>
    have p := (claim_iff ..).mp a
    have k := (supported_iff ..).mpr p.1
    simp [price,priceClaim,u,supported,k]

end Dogma.Personal.SuretyQuality.BeforeChoice
