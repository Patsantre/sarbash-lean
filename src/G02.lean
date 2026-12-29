import R2Common

#print axioms B.optimal
#print axioms B.bound
#print axioms B.common
#print axioms B.leastChange


namespace B.M1095
structure Facts where
  debt : Nat
  paid : Nat
  pending : Nat
  received : Bool
def basis (f : Facts) (r : Bool) : Basis :=
  ⟨true,
   false,
   f.debt,
   f.paid + (if f.received || r then f.pending else 0),
   f.debt⟩
def score (f : Facts) (r : Bool) : Nat := amount (basis f r)
def t0 : Facts := ⟨1000, 400, 600, false⟩
def t1 : Facts := ⟨1000, 400, 600, true⟩
def t2 : Facts := ⟨1000, 0, 600, false⟩

theorem reconstruct (f : Facts) (r : Bool) :
    best (basis f r) (score f r) ∧ ∀ n, best (basis f r) n → n = score f r :=
  ⟨optimal _, fun n => (bound _ n).mp⟩

theorem consequence (f : Facts) : score f false + min f.debt (f.paid + if f.received then f.pending else 0) = f.debt := by
  simp [score,basis,amount]; split <;> omega

theorem examples :
    score t0 false = 600 ∧
    score t0 true = 0 ∧
    score t1 false = 0 ∧
    score t1 true = 0 ∧
    score t2 false = 1000 ∧
    score t2 true = 400 := by decide

theorem joint0 :
    ¬ (∃ n, best (basis t0 false) n ∧ best (basis t0 true) n) ∧
    (∃ n, best (basis t0 false) n) ∧ (∃ n, best (basis t0 true) n) :=
  leastChange _ _ (by decide)

theorem joint1 : (∃ n, best (basis t1 false) n ∧ best (basis t1 true) n) :=
  (common _ _).mpr (by decide)

theorem joint2 :
    ¬ (∃ n, best (basis t2 false) n ∧ best (basis t2 true) n) ∧
    (∃ n, best (basis t2 false) n) ∧ (∃ n, best (basis t2 true) n) :=
  leastChange _ _ (by decide)
theorem sequence (d x y : Nat) : d - x - y = d - (x + y) ∧ d - x - y = d - y - x := by omega
end B.M1095
#print axioms B.M1095.reconstruct
#print axioms B.M1095.consequence
#print axioms B.M1095.examples
#print axioms B.M1095.joint0
#print axioms B.M1095.joint1
#print axioms B.M1095.joint2
#print axioms B.M1095.sequence


namespace B.M1114
structure Facts where
  action : Bool
  chosen : Bool
  satisfied : Bool
def basis (f : Facts) (r : Bool) : Basis :=
  ⟨true,
   f.satisfied || (f.chosen && (f.action || r)),
   1,
   0,
   1⟩
def score (f : Facts) (r : Bool) : Nat := amount (basis f r)
def t0 : Facts := ⟨false, true, false⟩
def t1 : Facts := ⟨true, true, false⟩
def t2 : Facts := ⟨false, true, true⟩

theorem reconstruct (f : Facts) (r : Bool) :
    best (basis f r) (score f r) ∧ ∀ n, best (basis f r) n → n = score f r :=
  ⟨optimal _, fun n => (bound _ n).mp⟩

theorem consequence (f : Facts) : f.action = false → f.satisfied = false → score f false = 1 := by
  intro h j; simp [score,basis,amount,h,j]

theorem examples :
    score t0 false = 1 ∧
    score t0 true = 0 ∧
    score t1 false = 0 ∧
    score t1 true = 0 ∧
    score t2 false = 0 ∧
    score t2 true = 0 := by decide

theorem joint0 :
    ¬ (∃ n, best (basis t0 false) n ∧ best (basis t0 true) n) ∧
    (∃ n, best (basis t0 false) n) ∧ (∃ n, best (basis t0 true) n) :=
  leastChange _ _ (by decide)

theorem joint1 : (∃ n, best (basis t1 false) n ∧ best (basis t1 true) n) :=
  (common _ _).mpr (by decide)

theorem joint2 : (∃ n, best (basis t2 false) n ∧ best (basis t2 true) n) :=
  (common _ _).mpr (by decide)
end B.M1114
#print axioms B.M1114.reconstruct
#print axioms B.M1114.consequence
#print axioms B.M1114.examples
#print axioms B.M1114.joint0
#print axioms B.M1114.joint1
#print axioms B.M1114.joint2


namespace B.M1126
structure Facts where
  available : Bool
  own : Bool
  surety : Bool
def basis (f : Facts) (r : Bool) : Basis :=
  ⟨f.available && (f.own || (f.surety && !r)),
   false,
   1,
   0,
   1⟩
def score (f : Facts) (r : Bool) : Nat := amount (basis f r)
def t0 : Facts := ⟨true, false, false⟩
def t1 : Facts := ⟨true, false, true⟩
def t2 : Facts := ⟨true, true, false⟩
def t3 : Facts := ⟨false, true, false⟩

theorem reconstruct (f : Facts) (r : Bool) :
    best (basis f r) (score f r) ∧ ∀ n, best (basis f r) n → n = score f r :=
  ⟨optimal _, fun n => (bound _ n).mp⟩

theorem consequence (f : Facts) : f.own = true → score f false = score f true := by
  intro h; simp [score,basis,h]

theorem examples :
    score t0 false = 0 ∧
    score t0 true = 0 ∧
    score t1 false = 1 ∧
    score t1 true = 0 ∧
    score t2 false = 1 ∧
    score t2 true = 1 ∧
    score t3 false = 0 ∧
    score t3 true = 0 := by decide

theorem joint0 : (∃ n, best (basis t0 false) n ∧ best (basis t0 true) n) :=
  (common _ _).mpr (by decide)

theorem joint1 :
    ¬ (∃ n, best (basis t1 false) n ∧ best (basis t1 true) n) ∧
    (∃ n, best (basis t1 false) n) ∧ (∃ n, best (basis t1 true) n) :=
  leastChange _ _ (by decide)

theorem joint2 : (∃ n, best (basis t2 false) n ∧ best (basis t2 true) n) :=
  (common _ _).mpr (by decide)

theorem joint3 : (∃ n, best (basis t3 false) n ∧ best (basis t3 true) n) :=
  (common _ _).mpr (by decide)
end B.M1126
#print axioms B.M1126.reconstruct
#print axioms B.M1126.consequence
#print axioms B.M1126.examples
#print axioms B.M1126.joint0
#print axioms B.M1126.joint1
#print axioms B.M1126.joint2
#print axioms B.M1126.joint3


namespace B.M1140
structure Facts where
  price : Nat
  paid : Nat
  solid : Bool
def basis (f : Facts) (r : Bool) : Basis :=
  ⟨true,
   false,
   if f.solid then f.price else f.price / 2,
   if f.solid && !r then f.paid else 0,
   if f.solid then f.price else f.price / 2⟩
def score (f : Facts) (r : Bool) : Nat := amount (basis f r)
def t0 : Facts := ⟨100, 40, true⟩
def t1 : Facts := ⟨100, 100, true⟩
def t2 : Facts := ⟨100, 0, false⟩

theorem reconstruct (f : Facts) (r : Bool) :
    best (basis f r) (score f r) ∧ ∀ n, best (basis f r) n → n = score f r :=
  ⟨optimal _, fun n => (bound _ n).mp⟩

theorem consequence (f : Facts) : f.solid = true → (score f false = 0 ↔ f.price ≤ f.paid) := by
  intro h; simp [score,basis,amount,h]; omega

theorem examples :
    score t0 false = 60 ∧
    score t0 true = 100 ∧
    score t1 false = 0 ∧
    score t1 true = 100 ∧
    score t2 false = 50 ∧
    score t2 true = 50 := by decide

theorem joint0 :
    ¬ (∃ n, best (basis t0 false) n ∧ best (basis t0 true) n) ∧
    (∃ n, best (basis t0 false) n) ∧ (∃ n, best (basis t0 true) n) :=
  leastChange _ _ (by decide)

theorem joint1 :
    ¬ (∃ n, best (basis t1 false) n ∧ best (basis t1 true) n) ∧
    (∃ n, best (basis t1 false) n) ∧ (∃ n, best (basis t1 true) n) :=
  leastChange _ _ (by decide)

theorem joint2 : (∃ n, best (basis t2 false) n ∧ best (basis t2 true) n) :=
  (common _ _).mpr (by decide)
end B.M1140
#print axioms B.M1140.reconstruct
#print axioms B.M1140.consequence
#print axioms B.M1140.examples
#print axioms B.M1140.joint0
#print axioms B.M1140.joint1
#print axioms B.M1140.joint2


namespace B.M1152
structure Facts where
  capital : Nat
  interest : Nat
  special : Bool
  own : Nat
  inKind : Bool
def basis (f : Facts) (r : Bool) : Basis :=
  ⟨true,
   f.inKind && !r,
   f.capital + f.interest,
   if f.special && !r then f.own else (f.capital + f.interest) / 3,
   f.capital + f.interest⟩
def score (f : Facts) (r : Bool) : Nat := amount (basis f r)
def t0 : Facts := ⟨1000, 200, false, 600, false⟩
def t1 : Facts := ⟨1000, 200, true, 600, false⟩
def t2 : Facts := ⟨1000, 200, true, 600, true⟩

theorem reconstruct (f : Facts) (r : Bool) :
    best (basis f r) (score f r) ∧ ∀ n, best (basis f r) n → n = score f r :=
  ⟨optimal _, fun n => (bound _ n).mp⟩

theorem consequence (f : Facts) : f.special = false → f.inKind = false → (f.capital + f.interest) % 3 = 0 → score f false = 2 * ((f.capital + f.interest) / 3) := by
  intro h j k; simp [score,basis,amount,h,j]; omega

theorem examples :
    score t0 false = 800 ∧
    score t0 true = 800 ∧
    score t1 false = 600 ∧
    score t1 true = 800 ∧
    score t2 false = 0 ∧
    score t2 true = 800 := by decide

theorem joint0 : (∃ n, best (basis t0 false) n ∧ best (basis t0 true) n) :=
  (common _ _).mpr (by decide)

theorem joint1 :
    ¬ (∃ n, best (basis t1 false) n ∧ best (basis t1 true) n) ∧
    (∃ n, best (basis t1 false) n) ∧ (∃ n, best (basis t1 true) n) :=
  leastChange _ _ (by decide)

theorem joint2 :
    ¬ (∃ n, best (basis t2 false) n ∧ best (basis t2 true) n) ∧
    (∃ n, best (basis t2 false) n) ∧ (∃ n, best (basis t2 true) n) :=
  leastChange _ _ (by decide)
theorem equalThirds (d p x y : Nat) (total : p + x + y = d) (a : p = x) (b : x = y) : x = d / 3 ∧ x + y = d - p := by omega
end B.M1152
#print axioms B.M1152.reconstruct
#print axioms B.M1152.consequence
#print axioms B.M1152.examples
#print axioms B.M1152.joint0
#print axioms B.M1152.joint1
#print axioms B.M1152.joint2
#print axioms B.M1152.equalThirds


namespace B.M1166
structure Facts where
  portion : Nat
  recovered : Nat
  privateRisk : Bool
def basis (f : Facts) (r : Bool) : Basis :=
  ⟨true,
   false,
   f.portion + (if r || f.privateRisk then 0 else (f.portion - f.recovered) / 2),
   0,
   f.portion + (if r || f.privateRisk then 0 else (f.portion - f.recovered) / 2)⟩
def score (f : Facts) (r : Bool) : Nat := amount (basis f r)
def t0 : Facts := ⟨400, 0, false⟩
def t1 : Facts := ⟨400, 200, false⟩
def t2 : Facts := ⟨400, 400, false⟩
def t3 : Facts := ⟨400, 0, true⟩

theorem reconstruct (f : Facts) (r : Bool) :
    best (basis f r) (score f r) ∧ ∀ n, best (basis f r) n → n = score f r :=
  ⟨optimal _, fun n => (bound _ n).mp⟩

theorem consequence (f : Facts) : f.recovered ≥ f.portion → score f false = f.portion := by
  intro h; simp [score,basis,amount,Nat.sub_eq_zero_of_le h]

theorem examples :
    score t0 false = 600 ∧
    score t0 true = 400 ∧
    score t1 false = 500 ∧
    score t1 true = 400 ∧
    score t2 false = 400 ∧
    score t2 true = 400 ∧
    score t3 false = 400 ∧
    score t3 true = 400 := by decide

theorem joint0 :
    ¬ (∃ n, best (basis t0 false) n ∧ best (basis t0 true) n) ∧
    (∃ n, best (basis t0 false) n) ∧ (∃ n, best (basis t0 true) n) :=
  leastChange _ _ (by decide)

theorem joint1 :
    ¬ (∃ n, best (basis t1 false) n ∧ best (basis t1 true) n) ∧
    (∃ n, best (basis t1 false) n) ∧ (∃ n, best (basis t1 true) n) :=
  leastChange _ _ (by decide)

theorem joint2 : (∃ n, best (basis t2 false) n ∧ best (basis t2 true) n) :=
  (common _ _).mpr (by decide)

theorem joint3 : (∃ n, best (basis t3 false) n ∧ best (basis t3 true) n) :=
  (common _ _).mpr (by decide)
theorem risk (loss a b : Nat) (splitLoss : a + b = loss) (eq : a = b) : a = loss / 2 ∧ b = loss / 2 := by omega
end B.M1166
#print axioms B.M1166.reconstruct
#print axioms B.M1166.consequence
#print axioms B.M1166.examples
#print axioms B.M1166.joint0
#print axioms B.M1166.joint1
#print axioms B.M1166.joint2
#print axioms B.M1166.joint3
#print axioms B.M1166.risk


namespace B.M1177
structure Facts where
  principal : Nat
  paidEarlier : Nat
  works : Nat
def basis (f : Facts) (r : Bool) : Basis :=
  ⟨true,
   false,
   f.principal,
   if r then 0 else f.paidEarlier,
   f.works⟩
def score (f : Facts) (r : Bool) : Nat := amount (basis f r)
def t0 : Facts := ⟨1200, 1200, 1200⟩
def t1 : Facts := ⟨1200, 0, 1200⟩

theorem reconstruct (f : Facts) (r : Bool) :
    best (basis f r) (score f r) ∧ ∀ n, best (basis f r) n → n = score f r :=
  ⟨optimal _, fun n => (bound _ n).mp⟩

theorem consequence (f : Facts) : f.principal ≤ f.paidEarlier → score f false = 0 := by
  intro h; simp [score,basis,amount,Nat.sub_eq_zero_of_le h]

theorem examples :
    score t0 false = 0 ∧
    score t0 true = 1200 ∧
    score t1 false = 1200 ∧
    score t1 true = 1200 := by decide

theorem joint0 :
    ¬ (∃ n, best (basis t0 false) n ∧ best (basis t0 true) n) ∧
    (∃ n, best (basis t0 false) n) ∧ (∃ n, best (basis t0 true) n) :=
  leastChange _ _ (by decide)

theorem joint1 : (∃ n, best (basis t1 false) n ∧ best (basis t1 true) n) :=
  (common _ _).mpr (by decide)
end B.M1177
#print axioms B.M1177.reconstruct
#print axioms B.M1177.consequence
#print axioms B.M1177.examples
#print axioms B.M1177.joint0
#print axioms B.M1177.joint1


namespace B.M1179
structure Facts where
  loan : Nat
  work : Nat
  pair : Bool
  mature : Bool
  received : Bool
  ban : Bool
def basis (f : Facts) (r : Bool) : Basis :=
  ⟨f.pair && f.mature && (f.received || r),
   f.ban,
   f.loan,
   0,
   f.work⟩
def score (f : Facts) (r : Bool) : Nat := amount (basis f r)
def t0 : Facts := ⟨1200, 800, true, true, false, false⟩
def t1 : Facts := ⟨1200, 800, true, true, true, false⟩
def t2 : Facts := ⟨1200, 800, true, true, true, true⟩
def t3 : Facts := ⟨1200, 800, false, true, true, false⟩
def t4 : Facts := ⟨1200, 1200, true, true, true, false⟩

theorem reconstruct (f : Facts) (r : Bool) :
    best (basis f r) (score f r) ∧ ∀ n, best (basis f r) n → n = score f r :=
  ⟨optimal _, fun n => (bound _ n).mp⟩

theorem consequence (f : Facts) : score f false ≤ f.loan ∧ score f false ≤ f.work := by
  simp [score,basis,amount]; split <;> first | omega | (split <;> omega)

theorem examples :
    score t0 false = 0 ∧
    score t0 true = 800 ∧
    score t1 false = 800 ∧
    score t1 true = 800 ∧
    score t2 false = 0 ∧
    score t2 true = 0 ∧
    score t3 false = 0 ∧
    score t3 true = 0 ∧
    score t4 false = 1200 ∧
    score t4 true = 1200 := by decide

theorem joint0 :
    ¬ (∃ n, best (basis t0 false) n ∧ best (basis t0 true) n) ∧
    (∃ n, best (basis t0 false) n) ∧ (∃ n, best (basis t0 true) n) :=
  leastChange _ _ (by decide)

theorem joint1 : (∃ n, best (basis t1 false) n ∧ best (basis t1 true) n) :=
  (common _ _).mpr (by decide)

theorem joint2 : (∃ n, best (basis t2 false) n ∧ best (basis t2 true) n) :=
  (common _ _).mpr (by decide)

theorem joint3 : (∃ n, best (basis t3 false) n ∧ best (basis t3 true) n) :=
  (common _ _).mpr (by decide)

theorem joint4 : (∃ n, best (basis t4 false) n ∧ best (basis t4 true) n) :=
  (common _ _).mpr (by decide)
end B.M1179
#print axioms B.M1179.reconstruct
#print axioms B.M1179.consequence
#print axioms B.M1179.examples
#print axioms B.M1179.joint0
#print axioms B.M1179.joint1
#print axioms B.M1179.joint2
#print axioms B.M1179.joint3
#print axioms B.M1179.joint4
