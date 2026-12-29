
set_option autoImplicit false
namespace SarbashR2



def pair0723 (a b c : Bool) : Bool × Bool :=
  (a && c, a && c && !b)

def split0723 (a b c : Bool) : Bool := a && b && c

theorem difference0723 (a b c : Bool) :
    ((pair0723 a b c).1 ≠ (pair0723 a b c).2 ↔ split0723 a b c = true) := by
  cases a <;> cases b <;> cases c <;> decide

theorem example0723 :
    pair0723 true true true = (true, false) ∧
    pair0723 true false true = (true, true) := by decide




def fit0723 (forGeneral forSub exclusive g t : Bool) : Prop :=
  (forGeneral = true → g = true) ∧ (forSub = true → t = true) ∧
  (exclusive = true → ¬(g = true ∧ t = true))

theorem conflict0723 (a b c exclusive : Bool) :
    ((∃ g t, fit0723 (a && c) (b && c) exclusive g t) ↔
      (split0723 a b c && exclusive) = false) := by
  cases a <;> cases b <;> cases c <;> cases exclusive <;> unfold fit0723 <;> decide



theorem alternatives0723 (a b c : Bool) :
    fit0723 (a && c) (!a && b && c) true (pair0723 a b c).1 (!a && b && c) ∧
    fit0723 (a && c && !b) (b && c) true (pair0723 a b c).2 (b && c) := by
  cases a <;> cases b <;> cases c <;> unfold fit0723 <;> decide

end SarbashR2
#print axioms SarbashR2.difference0723
#print axioms SarbashR2.example0723
#print axioms SarbashR2.conflict0723
#print axioms SarbashR2.alternatives0723

namespace SarbashR2



def pair1019 (a b : Bool) : Bool × Bool := (!a && !b, !a)

def split1019 (a b : Bool) : Bool := !a && b

theorem difference1019 (a b : Bool) :
    ((pair1019 a b).1 ≠ (pair1019 a b).2 ↔ split1019 a b = true) := by
  cases a <;> cases b <;> decide

theorem example1019 :
    pair1019 false true = (false, true) ∧
    pair1019 false false = (true, true) := by decide




def fit1019 (a b demand judicial : Bool) : Prop :=
  (a = false → demand = true) ∧ (b = true → judicial = false) ∧
  (judicial = true → demand = true)

theorem conflict1019 (a b : Bool) :
    ((∃ r, fit1019 a b r r) ↔ split1019 a b = false) := by
  cases a <;> cases b <;> unfold fit1019 <;> decide


theorem separate1019 (a b : Bool) :
    fit1019 a b (pair1019 a b).2 (pair1019 a b).1 ∧
    (split1019 a b = true → ∀ d j, fit1019 a b d j → d = true ∧ j = false) := by
  cases a <;> cases b <;> unfold fit1019 <;> decide

end SarbashR2
#print axioms SarbashR2.difference1019
#print axioms SarbashR2.example1019
#print axioms SarbashR2.conflict1019
#print axioms SarbashR2.separate1019

namespace SarbashR2


def pair1628 (demand refused silence offset debit specialBar : Bool) : Bool × Bool :=
  let ground := demand && (refused || silence)
  (ground && !(offset || debit || specialBar), ground)

def split1628 (demand refused silence offset debit specialBar : Bool) : Bool :=
  demand && (refused || silence) && (offset || debit || specialBar)

theorem diff1628 : ∀ a b c d e f : Bool,
    ((pair1628 a b c d e f).1 ≠ (pair1628 a b c d e f).2 ↔
      split1628 a b c d e f = true) := by decide

theorem direction1628 : ∀ a b c d e f : Bool,
    (pair1628 a b c d e f).1 = true → (pair1628 a b c d e f).2 = true := by decide

theorem witness1628 :
    pair1628 true true false true false false = (false, true) := rfl

theorem control1628 :
    pair1628 true true false false false false = (true, true) := rfl

end SarbashR2
#print axioms SarbashR2.diff1628
#print axioms SarbashR2.direction1628
#print axioms SarbashR2.witness1628
#print axioms SarbashR2.control1628

namespace SarbashR2


def pair1687 (lateSupply reciprocal mainChange suretyBan statutoryExclusion : Bool) : Bool × Bool :=
  let available := lateSupply && reciprocal && !mainChange && !statutoryExclusion
  (available, available && !suretyBan)

def split1687 (lateSupply reciprocal mainChange suretyBan statutoryExclusion : Bool) : Bool :=
  lateSupply && reciprocal && !mainChange && suretyBan && !statutoryExclusion

theorem diff1687 : ∀ a b c d e : Bool,
    ((pair1687 a b c d e).1 ≠ (pair1687 a b c d e).2 ↔
      split1687 a b c d e = true) := by decide

theorem direction1687 : ∀ a b c d e : Bool,
    (pair1687 a b c d e).2 = true → (pair1687 a b c d e).1 = true := by decide

theorem witness1687 :
    pair1687 true true false true false = (true, false) := rfl

theorem control1687 :
    pair1687 true true false false false = (true, true) := rfl

end SarbashR2
#print axioms SarbashR2.diff1687
#print axioms SarbashR2.direction1687
#print axioms SarbashR2.witness1687
#print axioms SarbashR2.control1687

namespace SarbashR2


def pair1865 (refused sent elapsed approved : Bool) : Bool × Bool :=
  (refused, refused && !(sent && elapsed && !approved))

def split1865 (refused sent elapsed approved : Bool) : Bool :=
  refused && sent && elapsed && !approved

theorem diff1865 : ∀ a b c d : Bool,
    ((pair1865 a b c d).1 ≠ (pair1865 a b c d).2 ↔
      split1865 a b c d = true) := by decide

theorem direction1865 : ∀ a b c d : Bool,
    (pair1865 a b c d).2 = true → (pair1865 a b c d).1 = true := by decide

theorem witness1865 :
    pair1865 true true true false = (true, false) := rfl

theorem control1865 :
    pair1865 false true true false = (false, false) := rfl

end SarbashR2
#print axioms SarbashR2.diff1865
#print axioms SarbashR2.direction1865
#print axioms SarbashR2.witness1865
#print axioms SarbashR2.control1865

namespace SarbashR2







def pair2115 (a b c d : Bool) : Bool × Bool :=
  (a && b && c, a && b && c && !d)

def split2115 (a b c d : Bool) : Bool := a && b && c && d

theorem divergence2115 : ∀ a b c d : Bool,
    (pair2115 a b c d).1 ≠ (pair2115 a b c d).2 ↔ split2115 a b c d = true := by decide

theorem example2115 : pair2115 true true true true = (true, false) := by decide
theorem control2115 : pair2115 true true true false = (true, true) := by decide

#print axioms SarbashR2.divergence2115
#print axioms SarbashR2.example2115
#print axioms SarbashR2.control2115

end SarbashR2

namespace SarbashR2





def pair2273 (a b : Bool) : Bool × Bool :=
  (b, a || b)

def split2273 (a b : Bool) : Bool := a && !b

theorem divergence2273 : ∀ a b : Bool,
    (pair2273 a b).1 ≠ (pair2273 a b).2 ↔ split2273 a b = true := by decide

theorem example2273 : pair2273 true false = (false, true) := by decide
theorem control2273 : pair2273 true true = (true, true) := by decide

#print axioms SarbashR2.divergence2273
#print axioms SarbashR2.example2273
#print axioms SarbashR2.control2273

end SarbashR2

namespace SarbashR2






def pair2504 (a b c : Bool) : Bool × Bool :=
  ((a && !b) || c, c)

def split2504 (a b c : Bool) : Bool := a && !b && !c

theorem divergence2504 : ∀ a b c : Bool,
    (pair2504 a b c).1 ≠ (pair2504 a b c).2 ↔ split2504 a b c = true := by decide

theorem example2504 : pair2504 true false false = (true, false) := by decide
theorem control2504 : pair2504 false false false = (false, false) := by decide

#print axioms SarbashR2.divergence2504
#print axioms SarbashR2.example2504
#print axioms SarbashR2.control2504

end SarbashR2

namespace SarbashR2





def pair2755 (a b : Bool) : Bool × Bool :=
  (!a && !b, !a || !b)

def split2755 (a b : Bool) : Bool := a != b

theorem divergence2755 : ∀ a b : Bool,
    (pair2755 a b).1 ≠ (pair2755 a b).2 ↔ split2755 a b = true := by decide

theorem example2755 : pair2755 false true = (false, true) := by decide
theorem control2755 : pair2755 false false = (true, true) := by decide

#print axioms SarbashR2.divergence2755
#print axioms SarbashR2.example2755
#print axioms SarbashR2.control2755


def effective2755 (r v : Bool) : Bool := r && !v


def modes2755 (s e j h f : Bool) : Bool :=
  (j || h || f) && !(j && h) && !(j && f) && !(h && f) && (s == h) && (e == f)

theorem priority2755 : ∀ s r v : Bool,
    let e := effective2755 r v
    ((∃ j h f, modes2755 s e j h f = true) ↔ (s && e) = false) ∧
    (∀ j h f, modes2755 s e j h f = true →
      j = (pair2755 s e).1 ∧ h = s ∧ f = e) ∧
    (v = true → pair2755 s e = pair2755 s false) := by decide

theorem doubleClause2755 :
    pair2755 true true = (false, false) ∧
    (∀ j h f, modes2755 true true j h f = false) ∧
    modes2755 true (effective2755 true true) false true false = true := by decide

#print axioms SarbashR2.priority2755
#print axioms SarbashR2.doubleClause2755

end SarbashR2

namespace SarbashR2
inductive Input where
  | M0723 (a b c : Bool)
  | M1019 (a b : Bool)
  | M1628 (a b c d e f : Bool)
  | M1687 (a b c d e : Bool)
  | M1865 (a b c d : Bool)
  | M2115 (a b c d : Bool)
  | M2273 (a b : Bool)
  | M2504 (a b c : Bool)
  | M2755 (a b : Bool)
deriving DecidableEq
def answers : Input → Bool × Bool
  | .M0723 a b c => pair0723 a b c
  | .M1019 a b => pair1019 a b
  | .M1628 a b c d e f => pair1628 a b c d e f
  | .M1687 a b c d e => pair1687 a b c d e
  | .M1865 a b c d => pair1865 a b c d
  | .M2115 a b c d => pair2115 a b c d
  | .M2273 a b => pair2273 a b
  | .M2504 a b c => pair2504 a b c
  | .M2755 a b => pair2755 a b
def separates : Input → Bool
  | .M0723 a b c => split0723 a b c
  | .M1019 a b => split1019 a b
  | .M1628 a b c d e f => split1628 a b c d e f
  | .M1687 a b c d e => split1687 a b c d e
  | .M1865 a b c d => split1865 a b c d
  | .M2115 a b c d => split2115 a b c d
  | .M2273 a b => split2273 a b
  | .M2504 a b c => split2504 a b c
  | .M2755 a b => split2755 a b


def blocked : Input → Bool
  | .M2755 s e => s && e
  | _ => false

inductive Verdict where
  | on | off | fork | priority
deriving DecidableEq

def verdict (i : Input) : Verdict :=
  if blocked i then .priority
  else if separates i then .fork
  else if (answers i).1 then .on else .off

def fixed : Verdict → Option Bool
  | .on => some true
  | .off => some false
  | _ => none


def Entails (i : Input) (b : Bool) : Prop :=
  blocked i = false ∧ (answers i).1 = b ∧ (answers i).2 = b

theorem separation (i : Input) :
    separates i = true ↔ (answers i).1 ≠ (answers i).2 := by
  cases i with
  | M0723 a b c => exact (difference0723 a b c).symm
  | M1019 a b => exact (difference1019 a b).symm
  | M1628 a b c d e f => exact (diff1628 a b c d e f).symm
  | M1687 a b c d e => exact (diff1687 a b c d e).symm
  | M1865 a b c d => exact (diff1865 a b c d).symm
  | M2115 a b c d => exact (divergence2115 a b c d).symm
  | M2273 a b => exact (divergence2273 a b).symm
  | M2504 a b c => exact (divergence2504 a b c).symm
  | M2755 a b => exact (divergence2755 a b).symm

theorem reliable (i : Input) (b : Bool) :
    fixed (verdict i) = some b ↔ Entails i b := by
  have h := separation i
  unfold verdict Entails
  cases hs : separates i <;> cases blocked i <;>
    cases ha : (answers i).1 <;> cases hb : (answers i).2 <;> cases b <;>
    simp_all [fixed]

theorem noOpposites (i : Input) : ¬ (Entails i true ∧ Entails i false) := by
  rintro ⟨h,g⟩
  exact Bool.noConfusion (h.2.1.symm.trans g.2.1)


def Accurate (f : Input → Option Bool) : Prop :=
  ∀ i b, f i = some b ↔ Entails i b

theorem commonModel : ∃ f, Accurate f ∧ ∀ g, Accurate g → g = f := by
  refine ⟨fun i => fixed (verdict i), reliable, ?_⟩
  intro g hg
  funext i
  change g i = fixed (verdict i)
  have eqv (b : Bool) := (hg i b).trans (reliable i b).symm
  cases a : g i <;> cases b : fixed (verdict i)
  · rfl
  · rename_i x
    have h := (eqv x).mpr b
    simp [a] at h
  · rename_i x
    have h := (eqv x).mp a
    simp [b] at h
  · rename_i x y
    exact ((eqv x).mp a).symm.trans b


theorem noUnqualifiedMerge :
    ¬ ∃ f : Input → Bool, ∀ i, f i = (answers i).1 ∧ f i = (answers i).2 := by
  rintro ⟨f,h⟩
  have k := h (.M2755 false true)
  exact Bool.noConfusion (k.1.symm.trans k.2 : false = true)


def Robust (possible : Input → Prop) (b : Bool) : Prop :=
  (∃ i, possible i) ∧ ∀ i, possible i → Entails i b

theorem robustUnique {p : Input → Prop} {a b : Bool} (u : Robust p a) (v : Robust p b) : a = b := by
  obtain ⟨i,h⟩ := u.1
  exact (u.2 i h).2.1.symm.trans (v.2 i h).2.1

theorem refinement {p q : Input → Prop} {a : Bool} (h : Robust p a)
    (n : ∃ i, q i) (sub : ∀ i, q i → p i) : Robust q a :=
  ⟨n, fun i hi => h.2 i (sub i hi)⟩


structure Transfer where
  subsidiary : Bool
  offered : Bool
  refused : Bool
  sent : Bool
  elapsed : Bool
  approved : Bool

def liability (t : Transfer) : Input :=
  .M2755 t.subsidiary (effective2755 t.offered t.refused)

def oldCover (t : Transfer) : Option Input :=
  if t.offered then some (.M1865 t.refused t.sent t.elapsed t.approved) else none

theorem noSilentSubstitution (t : Transfer) (h : t.offered = false) :
    oldCover t = none := by simp [oldCover,h]

theorem jointBoundary : ∀ s v n e a : Bool,
    let t : Transfer := ⟨s,true,v,n,e,a⟩
    let q := Input.M1865 v n e a
    oldCover t = some q ∧
    ((verdict (liability t) = .fork ∧ verdict q = .fork) ↔
        s = true ∧ v = true ∧ n = true ∧ e = true ∧ a = false) ∧
    (verdict (liability t) = .priority → verdict q = .off) := by decide

theorem turnover :
    let t : Transfer := ⟨true,true,false,true,true,false⟩
    let u := {t with refused := true}
    (verdict (liability t), (oldCover t).map verdict) = (.priority, some .off) ∧
    (verdict (liability u), (oldCover u).map verdict) = (.fork, some .fork) :=
  ⟨rfl,rfl⟩
end SarbashR2
#print axioms SarbashR2.separation
#print axioms SarbashR2.reliable
#print axioms SarbashR2.noOpposites
#print axioms SarbashR2.commonModel
#print axioms SarbashR2.noUnqualifiedMerge
#print axioms SarbashR2.robustUnique
#print axioms SarbashR2.refinement
#print axioms SarbashR2.noSilentSubstitution
#print axioms SarbashR2.jointBoundary
#print axioms SarbashR2.turnover
