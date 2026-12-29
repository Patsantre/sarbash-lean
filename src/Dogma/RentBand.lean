import Dogma.RentReviewed
set_option autoImplicit false
namespace Dogma.Unilateral.RentReview.Band




inductive Reading where | both | riseOnly deriving Repr,DecidableEq
inductive Limit where | notRequired | fits | exceeds | noComparison deriving Repr,DecidableEq

def relates (s : Sample) (b : Bond) (x y : Quote) :=
  s.original==b && x.series==s.forSeries && y.series==s.forSeries &&
  b.object==.money s.forSeries.currency && x.period==s.start && y.period==s.finish &&
  decide (x.period<y.period ∧ 0<x.rate ∧ 0<y.rate)

def Comparable (s : Sample) (b : Bond) (x y : Quote) :=
  s.original=b ∧ x.series=s.forSeries ∧ y.series=s.forSeries ∧
  b.object=.money s.forSeries.currency ∧ x.period=s.start ∧ y.period=s.finish ∧
  x.period<y.period ∧ 0<x.rate ∧ 0<y.rate

theorem related (s b x y) : relates s b x y=true ↔ Comparable s b x y := by
  simp [relates,Comparable,and_assoc]

def limit (v : Reading) (b : Bond) (n : Nat) (s : Sample) (x y : Quote) :=
  if v=Reading.riseOnly ∧ n<b.units then Limit.notRequired
  else if relates s b x y then
    if (if b.units<n then decide (n*x.rate≤b.units*y.rate) else decide (b.units*y.rate≤n*x.rate))
      then .fits else .exceeds
  else .noComparison

def Proportion (b : Bond) (n : Nat) (x y : Quote) :=
  (b.units<n → n*x.rate≤b.units*y.rate) ∧ (n<b.units → b.units*y.rate≤n*x.rate)

def Finding (v : Reading) (b : Bond) (n : Nat) (s : Sample) (x y : Quote) : Limit → Prop
  | .notRequired => v=.riseOnly ∧ n<b.units
  | .fits => (v=.both ∨ b.units<n) ∧ Comparable s b x y ∧ Proportion b n x y
  | .exceeds => (v=.both ∨ b.units<n) ∧ Comparable s b x y ∧ ¬Proportion b n x y
  | .noComparison => (v=.both ∨ b.units<n) ∧ ¬Comparable s b x y

theorem limit_iff (v b n s x y z) (d : n≠b.units) :
    limit v b n s x y=z ↔ Finding v b n s x y z := by
  rcases Nat.lt_or_gt_of_ne d with l|r
  · have h : ¬b.units<n := by omega
    cases v <;> cases z <;> cases g : relates s b x y <;>
      by_cases t : b.units*y.rate≤n*x.rate <;>
      simp [Finding,limit,←related,g,h,l,t,Proportion]
  · have h : ¬n<b.units := by omega
    cases v <;> cases z <;> cases g : relates s b x y <;>
      by_cases t : n*x.rate≤b.units*y.rate <;>
      simp [Finding,limit,←related,g,h,r,t,Proportion]

theorem rise (v b n s x y) (l : b.units<n) :
    limit v b n s x y=.fits ↔ compareAt s b n x y=.no := by
  rw [limit_iff _ _ _ _ _ _ _ (Nat.ne_of_gt l),ratio]
  simp [Finding,Proportion,l,show ¬n<b.units from by omega,Comparable,and_assoc]

theorem fall (b n s x y) (l : n<b.units) :
    limit .riseOnly b n s x y=.notRequired ∧
    (limit .both b n s x y=.fits ↔ Comparable s b x y ∧ b.units*y.rate≤n*x.rate) := by
  simp [limit_iff _ _ _ _ _ _ _ (Nat.ne_of_lt l),Finding,Proportion,l,
    show ¬b.units<n from by omega]

theorem direction (b n s x y) (d : n≠b.units) (ok : limit .both b n s x y=.fits) :
    (b.units<n → x.rate<y.rate) ∧ (n<b.units → y.rate<x.rate) := by
  obtain ⟨_,⟨_,_,_,_,_,_,_,p,q⟩,u,v⟩ := (limit_iff _ _ _ _ _ _ _ d).mp ok
  constructor
  · intro k
    apply Nat.lt_of_not_ge;intro h
    exact Nat.not_lt_of_ge (u k) (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left _ h) (Nat.mul_lt_mul_of_pos_right k p))
  · intro k
    apply Nat.lt_of_not_ge;intro h
    exact Nat.not_lt_of_ge (v k) (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left _ h) (Nat.mul_lt_mul_of_pos_right k q))

end Dogma.Unilateral.RentReview.Band
