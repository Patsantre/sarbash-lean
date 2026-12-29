import Dogma.FaithRent
import Dogma.Vacate


set_option autoImplicit false
namespace Dogma.Unilateral.RentReview

def conclusion (risk : Evidence) := Evidence.conclude risk.options (!·)

theorem asks (r : Evidence) (b) : (conclusion r).allows b=true ↔ r.allows (!b)=true := by
  cases r <;> cases b <;> decide

def setting (q : Question) (b : Bond) (p : PriceTerm) (n : Nat) :=
  q.c.first.commercialHere && q.c.second.commercialHere && p.source==.agreement &&
    decide (b.units<n)

def advise (q b p n r) :=
  if setting q b p n then
    (propose .notAll q b p n r).map fun z => (z.1,conclusion z.2)
  else none

theorem review (q b p n r a) :
    advise q b p n r=some a ↔
      q.c.first.commercialHere=true ∧ q.c.second.commercialHere=true ∧ p.source=.agreement ∧
      b.units<n ∧ leaseFor q b=true ∧ b=p.original ∧
      Power .notAll q p.source ∧ q.act=.alter ∧ Faith.within p.limit n=true ∧
      a=({b with units:=n},conclusion r) := by
  unfold advise setting
  split
  · next h =>
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    have x : 0<n := by omega
    have y : n≠b.units := by omega
    simp [h.1.1.1,h.1.1.2,h.1.2,h.2,Option.map_eq_some',propose_iff,leaseFor,x,y,and_assoc,
      eq_comm (a:=a)]
  · next h =>
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at h
    apply iff_of_false (by intro k; cases k)
    exact fun u => h ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1⟩

structure Basis where
  office : Key
  method : Key
  currency : Key
  deriving Repr, DecidableEq
structure Quote where
  series : Basis
  period : Nat
  rate : Nat
  deriving Repr, DecidableEq
structure Sample where
  original : Bond
  forSeries : Basis
  start : Nat
  finish : Nat
  deriving Repr, DecidableEq

def compareAt (s : Sample) (b : Bond) (n : Nat) (x y : Quote) :=
  if s.original=b ∧ x.series=s.forSeries ∧ y.series=s.forSeries ∧
      b.object=.money s.forSeries.currency ∧ x.period=s.start ∧ y.period=s.finish ∧
      x.period<y.period ∧ 0<x.rate ∧ 0<y.rate then
    if b.units*y.rate<n*x.rate then Evidence.yes else .no
  else .unknown

theorem ratio (s b n x y) : compareAt s b n x y=.no ↔
    s.original=b ∧ x.series=s.forSeries ∧ y.series=s.forSeries ∧
    b.object=.money s.forSeries.currency ∧ x.period=s.start ∧ y.period=s.finish ∧
    x.period<y.period ∧ 0<x.rate ∧ 0<y.rate ∧ n*x.rate≤b.units*y.rate := by
  unfold compareAt
  generalize n*x.rate=u
  generalize b.units*y.rate=w
  split
  · next h =>
    obtain ⟨a,d,e,f,g,j,k,o,t⟩ := h
    split
    · next bad =>
      apply iff_of_false (by decide)
      rintro ⟨_,_,_,_,_,_,_,_,_,le⟩
      omega
    · next ok => exact iff_of_true rfl ⟨a,d,e,f,g,j,k,o,t,by omega⟩
  · next h =>
    apply iff_of_false (by intro k; cases k)
    rintro ⟨a,d,e,f,g,j,k,o,t,_⟩
    exact h ⟨a,d,e,f,g,j,k,o,t⟩

end Dogma.Unilateral.RentReview
