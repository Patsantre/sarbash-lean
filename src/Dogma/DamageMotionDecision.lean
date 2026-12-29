import Dogma.DamageMotion
set_option autoImplicit false
namespace Dogma.DamageMotion
open Redress
open Injury.Estimate (Outcome decideClaim)





inductive Policy where | reserve | risk deriving Repr, DecidableEq
inductive Topic where
  | proof (p : Point) | defence (d : Defence) | file
  deriving Repr, DecidableEq

inductive Remedy where
  | damages (b : Bond)
  | penalty (v : Obligations.Penalty.Selected)
  deriving DecidableEq

inductive Result where
  | outside | pending
  | unclear (q : Topic) | conflict (q : Topic)
  | negative (p : Point) | shortfall (p : Point)
  | excluded (d : Defence) | notLiable | noSource (c : Claim)
  | valuation (o : Outcome) | overstatement | exhausted
  | grant (r : Remedy)
  deriving DecidableEq

def weigh (m : Policy) (q : Topic) (e : Evidence) (yes no : Result) : Result :=
  match e with
  | .yes => yes
  | .no => no
  | .conflict => .conflict q
  | .unknown =>
    match m, q with
    | .risk, .proof p => .shortfall p
    | .risk, .defence _ => no
    | _, _ => .unclear q

def weight (x : Case) (t : Moment) (d : Defence) := merits (recordOf x t d)
def liability (x : Case) (t : Moment) :=
  Fault.liable (Fault.resolve .business .text x.day.file (cutOff x t))
def impact (x : Case) : Injury.Impact := ⟨x.day.file,x.harm.loss,x.harm.known⟩
def original (x : Case) (t : Moment) := Injury.recovery (impact x) x.harm.cut (cutOff x t)

def standardAt (x : Case) (t : Moment) :=
  (x.harm.standard.filter fun p => p.1.through (cutOff x t)).map Prod.snd



def gross (x : Case) (t : Moment) :=
  decideClaim x.harm.loss.id (cutOff x t) (proofAt x t .presence) (proofAt x t .causation)
    x.harm.loss.units (standardAt x t) none

theorem gross_iff (x t n) :
    gross x t = .exact n ↔ proofAt x t .presence = .yes ∧ proofAt x t .causation = .yes ∧
      standardAt x t = some true ∧ 0 < x.harm.loss.units ∧ x.harm.loss.units = n := by
  unfold gross
  cases h : standardAt x t with
  | none => cases proofAt x t .presence <;> cases proofAt x t .causation <;> simp [decideClaim]
  | some q =>
    cases q
    · cases proofAt x t .presence <;> cases proofAt x t .causation <;>
        simp [decideClaim,Injury.Estimate.estimate,Option.filter]
    · simp only [Injury.Estimate.quantified,true_and]

def subtractPart (b : Bond) (n k : Nat) : Result :=
  if n < k then .overstatement
  else if n = k then .exhausted
  else .grant (.damages {b with units := n-k})

def amount (x : Case) (t : Moment) (k : Nat) : Result :=
  match original x t with
  | none => .noSource .damages
  | some b =>
    match gross x t with
    | .exact n => subtractPart b n k
    | o => .valuation o

def damages (m : Policy) (x : Case) (t : Moment) :=
  weigh m (.proof .presence) (proofAt x t .presence)
    (weigh m (.proof .causation) (proofAt x t .causation)
      (weigh m (.defence .admissibility) (weight x t .admissibility) (.excluded .admissibility)
        (weigh m (.defence .part) (weight x t .part)
          (amount x t x.harm.disputed) (amount x t 0)))
      (.negative .causation))
    (.negative .presence)

def penalty (x : Case) (t : Moment) : Result :=
  if Forfeit.status .business .text x.title x.day (cutOff x t) == .yes
    then .grant (.penalty x.title.chosen) else .noSource .penalty



def decideCase (m : Policy) (x : Case) (t : Moment) (c : Claim) : Result :=
  match phase x t with
  | .outside => .outside
  | .pending => .pending
  | .decided =>
    weigh m (.defence .liability) (weight x t .liability) (.excluded .liability)
      (weigh m .file (liability x t)
        (match c with | .damages => damages m x t | .penalty => penalty x t)
        .notLiable)

theorem before_decision (m x t c) (h : phase x t = .pending) :
    decideCase m x t c = .pending := by rw [decideCase,h]

theorem penalty_independent (m x t) (l : LossFile) :
    decideCase m {x with harm := l} t .penalty = decideCase m x t .penalty := rfl

theorem common_defence (m x t c) (h : finding x t .liability = some .yes) :
    decideCase m x t c = .excluded .liability := by
  simp [finding] at h
  simp [decideCase,h.1,weight,h.2,weigh]



def Source (x : Case) (t : Moment) (b : Bond) :=
  let s := cutOff x t
  let l := x.harm.loss
  let i := x.day.file.breach
  x.harm.cut.through s = true ∧ x.harm.known.through s = true ∧
    l.atTime.through x.harm.cut = true ∧ l.atTime.through x.harm.known = true ∧
    liability x t = .yes ∧ Interest i s l ∧ l.id ≠ i.debt.key ∧ newDuty i l = b

theorem original_iff (x t b) : original x t = some b ↔ Source x t b :=
  Injury.remedy (impact x) x.harm.cut (cutOff x t) b

def Balance (b : Bond) (n k : Nat) (r : Result) :=
  (n < k ∧ r = .overstatement) ∨ (n = k ∧ r = .exhausted) ∨
    ∃ u, 0 < u ∧ u+k = n ∧ r = .grant (.damages {b with units := u})

theorem subtract_iff (b n k r) : subtractPart b n k = r ↔ Balance b n k r := by
  unfold subtractPart Balance
  split
  · next h =>
    constructor
    · exact fun e => .inl ⟨h,e.symm⟩
    · rintro (⟨_,e⟩ | ⟨a,_⟩ | ⟨u,_,a,_⟩)
      · exact e.symm
      · omega
      · omega
  · split
    · next h =>
      constructor
      · exact fun e => .inr (.inl ⟨h,e.symm⟩)
      · rintro (⟨a,_⟩ | ⟨_,e⟩ | ⟨u,b,a,_⟩)
        · omega
        · exact e.symm
        · omega
    · constructor
      · exact fun e => .inr (.inr ⟨n-k,by omega,by omega,e.symm⟩)
      · rintro (⟨a,_⟩ | ⟨a,_⟩ | ⟨u,_,a,e⟩)
        · omega
        · omega
        · rw [show n-k = u by omega,e]

def AmountRule (x : Case) (t : Moment) (k : Nat) (r : Result) :=
  ((¬ ∃ b, Source x t b) ∧ r = .noSource .damages) ∨
    ∃ b, Source x t b ∧
      ((∃ n, gross x t = .exact n ∧ Balance b n k r) ∨
       ((∀ n, gross x t ≠ .exact n) ∧ r = .valuation (gross x t)))

theorem amount_iff (x t k r) : amount x t k = r ↔ AmountRule x t k r := by
  unfold AmountRule
  simp only [← original_iff]
  cases h : original x t with
  | none => simp [amount,h,eq_comm]
  | some b =>
    cases v : gross x t <;> simp [amount,h,v,subtract_iff,eq_comm (a := r)]

def Weighs (m : Policy) (q : Topic) (e : Evidence) (r : Result) (positive negative : Prop) :=
  (e = .yes ∧ positive) ∨ (e = .no ∧ negative) ∨ (e = .conflict ∧ r = .conflict q) ∨
  (e = .unknown ∧
    ((m = .reserve ∨ q = .file) ∧ r = .unclear q ∨
     (m = .risk ∧ ∃ p, q = .proof p ∧ r = .shortfall p) ∨
     (m = .risk ∧ (∃ d, q = .defence d) ∧ negative)))

theorem weigh_iff (m q e y n r) :
    weigh m q e y n = r ↔ Weighs m q e r (y = r) (n = r) := by
  cases e <;> cases q <;> cases m <;> simp [weigh,Weighs,eq_comm (a := r)]

def DamagesRule (m : Policy) (x : Case) (t : Moment) (r : Result) :=
  Weighs m (.proof .presence) (proofAt x t .presence) r
    (Weighs m (.proof .causation) (proofAt x t .causation) r
      (Weighs m (.defence .admissibility) (weight x t .admissibility) r
        (.excluded Defence.admissibility = r)
        (Weighs m (.defence .part) (weight x t .part) r
          (AmountRule x t x.harm.disputed r) (AmountRule x t 0 r)))
      (Result.negative .causation = r))
    (Result.negative .presence = r)

def Covered (x : Case) (t : Moment) :=
  Forfeit.Covered x.title x.day (cutOff x t) ∧ liability x t = .yes

def PenaltyRule (x : Case) (t : Moment) (r : Result) :=
  (Covered x t ∧ r = .grant (.penalty x.title.chosen)) ∨
  (¬ Covered x t ∧ r = .noSource .penalty)

theorem penalty_iff (x t r) : penalty x t = r ↔ PenaltyRule x t r := by
  have ok : Forfeit.status .business .text x.title x.day (cutOff x t) = .yes ↔ Covered x t :=
    Forfeit.right ..
  unfold penalty
  split <;> rename_i h <;> simp only [beq_iff_eq,ok] at h <;>
    simp [PenaltyRule,h,eq_comm (a := r)]

def Permitted (m : Policy) (x : Case) (t : Moment) (c : Claim) (r : Result) :=
  (phase x t = .outside ∧ r = .outside) ∨ (phase x t = .pending ∧ r = .pending) ∨
  (phase x t = .decided ∧ Weighs m (.defence .liability) (weight x t .liability) r
    (Result.excluded .liability = r)
    (Weighs m .file (liability x t) r
      (match c with | .damages => DamagesRule m x t r | .penalty => PenaltyRule x t r)
      (Result.notLiable = r)))

theorem permitted_iff (m x t c r) : decideCase m x t c = r ↔ Permitted m x t c r := by
  cases h : phase x t with
  | outside | pending => simp [decideCase,h,Permitted,eq_comm]
  | decided =>
    cases c <;> simp [decideCase,Permitted,h,damages,DamagesRule,weigh_iff,amount_iff,penalty_iff]

end Dogma.DamageMotion
