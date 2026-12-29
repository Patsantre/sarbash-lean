import R2Common

#print axioms B.optimal
#print axioms B.bound
#print axioms B.common
#print axioms B.leastChange


namespace B.M1618
structure Facts where
  debt : Nat
  paid : Nat
  limit : Nat
  breach : Bool
  subsidiary : Bool
def basis (f : Facts) (r : Bool) : Basis :=
  ⟨f.breach,
   f.subsidiary,
   f.debt,
   f.paid,
   if r then f.debt else f.limit⟩
def score (f : Facts) (r : Bool) : Nat := amount (basis f r)
def t0 : Facts := ⟨100, 30, 40, true, false⟩
def t1 : Facts := ⟨100, 30, 100, true, false⟩
def t2 : Facts := ⟨100, 30, 40, true, true⟩
def t3 : Facts := ⟨100, 100, 40, true, false⟩

theorem reconstruct (f : Facts) (r : Bool) :
    best (basis f r) (score f r) ∧ ∀ n, best (basis f r) n → n = score f r :=
  ⟨optimal _, fun n => (bound _ n).mp⟩

theorem consequence (f : Facts) : score f false ≤ f.limit ∧ score f false ≤ f.debt - f.paid := by
  simp [score,basis,amount]; split <;> first | omega | (split <;> omega)

theorem examples :
    score t0 false = 40 ∧
    score t0 true = 70 ∧
    score t1 false = 70 ∧
    score t1 true = 70 ∧
    score t2 false = 0 ∧
    score t2 true = 0 ∧
    score t3 false = 0 ∧
    score t3 true = 0 := by decide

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
theorem jointCollection (d p s : Nat) (hp : p ≤ d) (hs : s ≤ d - p) : p + s + (d - p - s) = d := by omega
end B.M1618
#print axioms B.M1618.reconstruct
#print axioms B.M1618.consequence
#print axioms B.M1618.examples
#print axioms B.M1618.joint0
#print axioms B.M1618.joint1
#print axioms B.M1618.joint2
#print axioms B.M1618.joint3
#print axioms B.M1618.jointCollection


namespace B.M1628
structure Facts where
  demand : Bool
  refused : Bool
  silence : Bool
  offset : Bool
  debit : Bool
  specialBar : Bool
def basis (f : Facts) (r : Bool) : Basis :=
  ⟨f.demand && (f.refused || f.silence),
   !r && (f.offset || f.debit || f.specialBar),
   1,
   0,
   1⟩
def score (f : Facts) (r : Bool) : Nat := amount (basis f r)
def t0 : Facts := ⟨true, true, false, true, false, false⟩
def t1 : Facts := ⟨true, true, false, false, false, false⟩
def t2 : Facts := ⟨true, false, false, false, false, false⟩
def t3 : Facts := ⟨true, false, true, false, false, false⟩
def t4 : Facts := ⟨true, true, false, false, true, false⟩
def t5 : Facts := ⟨true, true, false, false, false, true⟩

theorem reconstruct (f : Facts) (r : Bool) :
    best (basis f r) (score f r) ∧ ∀ n, best (basis f r) n → n = score f r :=
  ⟨optimal _, fun n => (bound _ n).mp⟩

theorem consequence (f : Facts) : f.offset = true → score f false = 0 := by
  intro a; simp [score,basis,amount, a]

theorem examples :
    score t0 false = 0 ∧
    score t0 true = 1 ∧
    score t1 false = 1 ∧
    score t1 true = 1 ∧
    score t2 false = 0 ∧
    score t2 true = 0 ∧
    score t3 false = 1 ∧
    score t3 true = 1 ∧
    score t4 false = 0 ∧
    score t4 true = 1 ∧
    score t5 false = 0 ∧
    score t5 true = 1 := by decide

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

theorem joint4 :
    ¬ (∃ n, best (basis t4 false) n ∧ best (basis t4 true) n) ∧
    (∃ n, best (basis t4 false) n) ∧ (∃ n, best (basis t4 true) n) :=
  leastChange _ _ (by decide)

theorem joint5 :
    ¬ (∃ n, best (basis t5 false) n ∧ best (basis t5 true) n) ∧
    (∃ n, best (basis t5 false) n) ∧ (∃ n, best (basis t5 true) n) :=
  leastChange _ _ (by decide)
theorem T19 :
    (¬ ∃ x y : Bool, x = true ∧ (x = true → y = true) ∧ y = false) ∧
    (∃ x y : Bool, (x = true → y = true) ∧ y = false) ∧
    (∃ x y : Bool, x = true ∧ y = false) ∧
    (∃ x y : Bool, x = true ∧ (x = true → y = true)) := by decide
end B.M1628
#print axioms B.M1628.reconstruct
#print axioms B.M1628.consequence
#print axioms B.M1628.examples
#print axioms B.M1628.joint0
#print axioms B.M1628.joint1
#print axioms B.M1628.joint2
#print axioms B.M1628.joint3
#print axioms B.M1628.joint4
#print axioms B.M1628.joint5
#print axioms B.M1628.T19


namespace B.M1632
structure Facts where
  price : Nat
  interest : Nat
  costs : Nat
  fine : Nat
  damage : Nat
  principalOnly : Bool
def basis (f : Facts) (r : Bool) : Basis :=
  ⟨true,
   false,
   f.price + f.interest + f.costs + f.fine + (f.damage - f.fine),
   0,
   if f.principalOnly && !r then f.price else f.price + f.interest + f.costs + f.fine + f.damage⟩
def score (f : Facts) (r : Bool) : Nat := amount (basis f r)
def t0 : Facts := ⟨100, 10, 5, 20, 30, false⟩
def t1 : Facts := ⟨100, 10, 5, 20, 30, true⟩
def t2 : Facts := ⟨100, 10, 5, 0, 30, false⟩
def t3 : Facts := ⟨100, 10, 5, 20, 0, false⟩

theorem reconstruct (f : Facts) (r : Bool) :
    best (basis f r) (score f r) ∧ ∀ n, best (basis f r) n → n = score f r :=
  ⟨optimal _, fun n => (bound _ n).mp⟩

theorem consequence (f : Facts) : f.principalOnly = true → score f false = f.price := by
  intro a; simp [score,basis,amount, a]; omega

theorem consequence2 (f : Facts) : score f true = f.price + f.interest + f.costs + max f.damage f.fine := by
  simp [score,basis,amount]; omega

theorem examples :
    score t0 false = 145 ∧
    score t0 true = 145 ∧
    score t1 false = 100 ∧
    score t1 true = 145 ∧
    score t2 false = 145 ∧
    score t2 true = 145 ∧
    score t3 false = 135 ∧
    score t3 true = 135 := by decide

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
end B.M1632
#print axioms B.M1632.reconstruct
#print axioms B.M1632.consequence
#print axioms B.M1632.consequence2
#print axioms B.M1632.examples
#print axioms B.M1632.joint0
#print axioms B.M1632.joint1
#print axioms B.M1632.joint2
#print axioms B.M1632.joint3


namespace B.M1648
structure Facts where
  debt : Nat
  cover : Nat
  ownBreach : Bool
  penalty : Nat
def basis (f : Facts) (r : Bool) : Basis :=
  ⟨true,
   false,
   min f.debt f.cover + (if f.ownBreach && !r then f.penalty else 0),
   0,
   min f.debt f.cover + (if f.ownBreach && !r then f.penalty else 0)⟩
def score (f : Facts) (r : Bool) : Nat := amount (basis f r)
def t0 : Facts := ⟨100, 100, true, 7⟩
def t1 : Facts := ⟨100, 100, false, 7⟩
def t2 : Facts := ⟨100, 40, true, 7⟩

theorem reconstruct (f : Facts) (r : Bool) :
    best (basis f r) (score f r) ∧ ∀ n, best (basis f r) n → n = score f r :=
  ⟨optimal _, fun n => (bound _ n).mp⟩

theorem consequence (f : Facts) : f.ownBreach = true → (f.debt < score f false ↔ f.debt < min f.debt f.cover + f.penalty) := by
  intro a; simp [score,basis,amount, a]

theorem examples :
    score t0 false = 107 ∧
    score t0 true = 100 ∧
    score t1 false = 100 ∧
    score t1 true = 100 ∧
    score t2 false = 47 ∧
    score t2 true = 40 := by decide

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
end B.M1648
#print axioms B.M1648.reconstruct
#print axioms B.M1648.consequence
#print axioms B.M1648.examples
#print axioms B.M1648.joint0
#print axioms B.M1648.joint1
#print axioms B.M1648.joint2


namespace B.M1650
structure Facts where
  joint : Bool
  firstRequired : Bool
  firstPassed : Bool
  debtorGate : Bool
def basis (f : Facts) (r : Bool) : Basis :=
  ⟨f.joint && f.debtorGate,
   f.firstRequired && !f.firstPassed && !r,
   1,
   0,
   1⟩
def score (f : Facts) (r : Bool) : Nat := amount (basis f r)
def t0 : Facts := ⟨true, false, false, true⟩
def t1 : Facts := ⟨true, true, false, true⟩
def t2 : Facts := ⟨true, true, true, true⟩
def t3 : Facts := ⟨true, false, false, false⟩
def t4 : Facts := ⟨false, false, false, true⟩

theorem reconstruct (f : Facts) (r : Bool) :
    best (basis f r) (score f r) ∧ ∀ n, best (basis f r) n → n = score f r :=
  ⟨optimal _, fun n => (bound _ n).mp⟩

theorem consequence (f : Facts) : f.debtorGate = false → score f false = 0 ∧ score f true = 0 := by
  intro a; simp [score,basis,amount, a]

theorem examples :
    score t0 false = 1 ∧
    score t0 true = 1 ∧
    score t1 false = 0 ∧
    score t1 true = 1 ∧
    score t2 false = 1 ∧
    score t2 true = 1 ∧
    score t3 false = 0 ∧
    score t3 true = 0 ∧
    score t4 false = 0 ∧
    score t4 true = 0 := by decide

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

theorem joint4 : (∃ n, best (basis t4 false) n ∧ best (basis t4 true) n) :=
  (common _ _).mpr (by decide)
end B.M1650
#print axioms B.M1650.reconstruct
#print axioms B.M1650.consequence
#print axioms B.M1650.examples
#print axioms B.M1650.joint0
#print axioms B.M1650.joint1
#print axioms B.M1650.joint2
#print axioms B.M1650.joint3
#print axioms B.M1650.joint4


namespace B.M1659
structure Facts where
  hundreds : Nat
  secondPct : Nat
def basis (f : Facts) (r : Bool) : Basis :=
  ⟨true,
   false,
   f.hundreds * 100,
   0,
   f.hundreds * (if r then 50 else f.secondPct)⟩
def score (f : Facts) (r : Bool) : Nat := amount (basis f r)
def t0 : Facts := ⟨1, 75⟩
def t1 : Facts := ⟨1, 50⟩
def t2 : Facts := ⟨1, 25⟩

theorem reconstruct (f : Facts) (r : Bool) :
    best (basis f r) (score f r) ∧ ∀ n, best (basis f r) n → n = score f r :=
  ⟨optimal _, fun n => (bound _ n).mp⟩

theorem consequence (f : Facts) : f.secondPct = 50 → score f false = score f true := by
  intro a; simp [score,basis,amount, a]

theorem examples :
    score t0 false = 75 ∧
    score t0 true = 50 ∧
    score t1 false = 50 ∧
    score t1 true = 50 ∧
    score t2 false = 25 ∧
    score t2 true = 50 := by decide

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
def unionCover (quarter : Nat) (same : Bool) := if same then quarter else 4 * quarter
theorem quarters : unionCover 25 false = 100 ∧ unionCover 25 true = 25 := by decide
theorem contributed (p a b : Nat) (weights : a + b = 100) : p * a + p * b = p * 100 := by rw [← Nat.mul_add, weights]
end B.M1659
#print axioms B.M1659.reconstruct
#print axioms B.M1659.consequence
#print axioms B.M1659.examples
#print axioms B.M1659.joint0
#print axioms B.M1659.joint1
#print axioms B.M1659.joint2
#print axioms B.M1659.quarters
#print axioms B.M1659.contributed
