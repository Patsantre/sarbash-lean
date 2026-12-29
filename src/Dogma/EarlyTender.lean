import Dogma.EarlySources
import Dogma.Instalments



set_option autoImplicit false
namespace Dogma.Early.Tender

inductive Advice where | mayOffer | refrain | resolve
  deriving Repr, DecidableEq

def counsel (s : Scope) (v : Loan) (x : Setting) (complete : Bool) : Advice :=
  if complete then
    match right s v x with
    | .yes => .mayOffer
    | .no => .refrain
    | .clash => .resolve
  else .resolve

theorem restraint (s x complete) (h : Trade s x) :
    counsel s .illustration x complete=.refrain ↔
      complete=true ∧ ¬∃ u,u∈Sources.sources x true := by
  rw [← Sources.prohibition s x h]
  cases complete <;> cases a : right s .illustration x <;> simp [counsel,a]

structure Terms where
  debt : Bond
  start : Moment
  places : List Standard.Rule
  part : Instalments.Policy
  deriving Repr, DecidableEq

structure File where
  context : Setting
  rulesKnown : Bool
  terms : Terms
  prior : List (Item Delivery)
  historyKnown : Bool
  proposed : Item Delivery
  whereAt : Nat
  deriving Repr, DecidableEq

def rest (f : File) :=
  let b := f.context.claim
  {b with units:=b.units-volume b f.proposed.time f.prior}

def mayTake (f : File) :=
  let b := f.context.claim
  f.historyKnown && f.terms.debt==b && b.creditor != b.debtor &&
    Trace.ordered (f.prior++[f.proposed]) &&
    f.prior.all (Instalments.admissible (f.terms.part.forDebt b) ·) &&
    f.proposed.time.earlier f.terms.start &&
    Standard.response .alternative f.terms.places f.whereAt==.yes &&
    Instalments.admissible (f.terms.part.forDebt (rest f)) f.proposed

theorem permitted (f : File) : mayTake f=true ↔
    f.historyKnown=true ∧ f.terms.debt=f.context.claim ∧
    f.context.claim.creditor≠f.context.claim.debtor ∧
    Trace.Admissible (f.prior++[f.proposed]) ∧
    (∀ x∈f.prior,Instalments.admissible (f.terms.part.forDebt f.context.claim) x=true) ∧
    f.proposed.time.earlier f.terms.start=true ∧
    Standard.Allowed .alternative f.terms.places f.whereAt ∧
    ((Qualifies (rest f) f.proposed ∧ f.proposed.what.units=(rest f).units) ∨
     Instalments.Divisible (f.terms.part.forDebt (rest f)) f.proposed) := by
  simp only [mayTake,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Trace.ordered_iff,
    List.all_eq_true,Standard.correct_iff,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => Instalments.admissible_iff _ _

def required (s v) (f : File) :=
  mayTake f && counsel s v f.context f.rulesKnown==.mayOffer &&
    Instalments.mustTake f.terms.part (rest f) f.proposed

theorem conjunction (s v f) : required s v f=true ↔
    mayTake f=true ∧ f.rulesKnown=true ∧ right s v f.context=.yes ∧
    Instalments.Due f.terms.part (rest f) f.proposed := by
  have a : counsel s v f.context f.rulesKnown=.mayOffer ↔
      f.rulesKnown=true ∧ right s v f.context=.yes := by
    cases f.rulesKnown <;> cases p : right s v f.context <;> simp [counsel,p]
  simp only [required,Bool.and_eq_true,beq_iff_eq,a,Instalments.must_iff,and_assoc]


def actual (f : File) (a : Response) :=
  if mayTake f then
    some ((rest f).units - (if a=.accepted then f.proposed.what.units else 0))
  else none

theorem payment (f a n) : actual f a=some n ↔
    mayTake f=true ∧ n+(if a=.accepted then f.proposed.what.units else 0)=(rest f).units := by
  cases h : mayTake f
  · simp [actual,h]
  · have k : f.proposed.what.units≤(rest f).units := by
      obtain ⟨_,_,_,_,_,_,_,t⟩ := (permitted ..).mp h
      rcases t with t|t
      · exact Nat.le_of_eq t.2
      · exact Nat.le_of_lt t.2.1
    cases a <;> simp [actual,h] <;> omega

def consider (f : File) (a : Response) (space : Bool) (harmless : Evidence) :=
  mayTake f && a==.refused && space && harmless==.yes &&
    (f.proposed.what.units==(rest f).units || !f.terms.part.inconvenience)

theorem reviewable (f a b h) : consider f a b h=true ↔
    mayTake f=true ∧ a=.refused ∧ b=true ∧ h=.yes ∧
    (f.proposed.what.units=(rest f).units ∨ f.terms.part.inconvenience=false) := by
  simp [consider,and_assoc]

end Dogma.Early.Tender
