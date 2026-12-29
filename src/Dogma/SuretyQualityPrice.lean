import Dogma.SuretyQualityFacts





set_option autoImplicit false

namespace Dogma.Personal.SuretyQuality
open RightBeforeSurety Promise

inductive Settlement where
  | quantityOnly | untilFixed
  deriving DecidableEq, Repr

def reserved (s : Settlement) (r : Nat) :=
  match s with
  | .quantityOnly => 0
  | .untilFixed => r

def admitted (f : Input) (l : Lot) :=
  linked f l && valid f && f.sale.quantity == RightBeforeSurety.price f &&
  l.offer.act.time.through (limit f l) && l.offer.place==l.site

def Admissible (f : Input) (l : Lot) :=
  Linked f l ∧ Facts f ∧ f.sale.quantity=RightBeforeSurety.price f ∧
  l.offer.act.time.through (limit f l)=true ∧ l.offer.place=l.site

theorem admitted_iff (f l) : admitted f l=true ↔ Admissible f l := by
  simp [admitted,Admissible,linked_iff,valid_iff,and_assoc]

theorem face (f l) (h : Admissible f l) :
    accepted f=receivedUnits l f.cut ∧ receivedUnits l f.cut ≤ RightBeforeSurety.price f := by
  have z : unitCost f=1 := by
    unfold unitCost
    split <;> have := h.2.2.1 <;> omega
  obtain ⟨a,_,c⟩ := physical f l h.1
  change volume (item f) f.cut (tape f) * unitCost f = _ ∧ _
  rw [z,a,Nat.mul_one,h.2.2.1.symm]
  exact ⟨rfl,c⟩

def availablePrice (f : Input) (l : Lot) (s : Settlement) :=
  accepted f - reserved s (pending l f.cut) - paid f



def supported (f : Input) (l : Lot) (s : Settlement) (n : Nat) :=
  admitted f l && decide (n ≤ availablePrice f l s) && inspect f n == some .supported

def Entitled (f : Input) (l : Lot) (s : Settlement) (n : Nat) :=
  Admissible f l ∧ born f=true ∧ f.sale.dueDay < f.cut.day ∧
  ¬ Prevented f ∧ ¬ Opposed f ∧ 0<n ∧
  ∃ p r, Received (cash f) f.cut (tape f) p ∧ Remainder l f.cut r ∧
    p+n ≤ RightBeforeSurety.price f ∧ p+n+reserved s r ≤ receivedUnits l f.cut

theorem supported_price_iff (f l s n) :
    supported f l s n=true ↔ Entitled f l s n := by
  simp only [supported,Bool.and_eq_true,admitted_iff,decide_eq_true_eq,beq_iff_eq,
    inspect_iff,RightBeforeSurety.Reading,Ready,Entitled,← received_iff,← remainder_iff,
    exists_eq_left',availablePrice]
  constructor
  · rintro ⟨⟨ok,max⟩,_,⟨b,p,c,t,k⟩,_,w⟩
    rw [(face f l ok).1] at max
    refine ⟨ok,b,t,k,w,p,paid f,pending l f.cut,rfl,rfl,c,?_⟩
    omega
  · rintro ⟨ok,b,t,k,w,p,_,_,rfl,rfl,c,u⟩
    change paid f+n+_ ≤ _ at u
    change paid f+n ≤ _ at c
    rw [(face f l ok).1]
    exact ⟨⟨ok,by omega⟩,ok.2.1,⟨b,p,c,t,k⟩,by omega,w⟩

def priceClaim (f : Input) (l : Lot) (s : Settlement) (c : Cover) (n : Nat) :=
  if supported f l s n then claim f c n else none

theorem price_iff (f l s c n q) :
    priceClaim f l s c n=some q ↔
      Entitled f l s n ∧ separate f c ∧ Coverage f c n ∧ Room c n ∧ q=address f c n := by
  unfold priceClaim
  split
  · next h =>
    have g := (supported_iff f n).mp ((beq_iff_eq ..).mp ((Bool.and_eq_true ..).mp h).2)
    rw [claim_iff]
    simp only [g,(supported_price_iff ..).mp h,true_and]
  · next h => simp [← supported_price_iff,h]


theorem original (f l s c n) (ok : Admissible f l)
    (clear : reserved s (pending l f.cut)=0) :
    priceClaim f l s c n=claim f c n := by
  cases e : claim f c n with
  | none => simp [priceClaim,e]
  | some q =>
    obtain ⟨g,_⟩ := (claim_iff ..).mp e
    have z := (supported_iff ..).mpr g
    obtain ⟨_,_,enough,_⟩ := (inspect_iff ..).mp z
    have max : n ≤ availablePrice f l s := by
      rw [availablePrice,clear]; omega
    simp [priceClaim,supported,(admitted_iff ..).mpr ok,max,z,e]




theorem interval (f l s c d n)
    (ok : Admissible f l) (b : born f=true) (past : f.sale.dueDay < f.cut.day)
    (possible : ¬ Prevented f) (free : ¬ Opposed f) (sep : separate f c)
    (raw : recover c (Plea.Bargain.apparent f.sale) f.cut=some d) :
    priceClaim f l s c n=some (address f c n) ↔
    0<n ∧ n ≤ min (receivedUnits l f.cut - reserved s (pending l f.cut) - paid f) d.qty := by
  have a := (face f l ok).1
  have u := (face f l ok).2
  by_cases pos : 0<n
  · have eq : priceClaim f l s c n=some (address f c n) ↔
        supported f l s n=true ∧ claim f c n=some (address f c n) := by
      unfold priceClaim; split <;> simp_all
    rw [eq,apparent_bound f c n _ d pos raw sep,← supported_iff]
    simp only [supported,Bool.and_eq_true,(admitted_iff ..).mpr ok,availablePrice,beq_iff_eq,
      decide_eq_true_eq,inspect_iff,RightBeforeSurety.Reading,Ready,ok.2.1,b,past,
      possible,free,pos,a,true_and,not_false_eq_true,and_true]
    omega
  rw [price_iff]
  simp [Entitled,pos]

theorem held_back (f l s c n q)
    (h : receivedUnits l f.cut < paid f+n+reserved s (pending l f.cut)) :
    priceClaim f l s c n ≠ some q := by
  intro k
  obtain ⟨⟨_,_,_,_,_,_,p,r,hp,hr,_,bound⟩,_⟩ := (price_iff ..).mp k
  rw [← (received_iff ..).mpr hp,← (remainder_iff ..).mpr hr] at bound
  exact Nat.not_le_of_gt h bound

end Dogma.Personal.SuretyQuality
