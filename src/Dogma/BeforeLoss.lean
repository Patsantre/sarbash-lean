import Dogma.ThreeClaims



set_option autoImplicit false
namespace Dogma.Overdue.Overlap.Dated
open Injury.Selection (Event)

abbrev Tape := List (Item Receipt)
def early (loss : Moment) (es : Tape) := es.filter (fun e => e.time.earlier loss)
def later (loss : Moment) (es : Tape) := es.filter (fun e => !e.time.earlier loss)

theorem divided (loss : Moment) (es : Tape) (e : Item Receipt) :
    (e ∈ es ↔ e ∈ early loss es ∨ e ∈ later loss es) ∧
    ¬(e ∈ early loss es ∧ e ∈ later loss es) := by
  cases h : e.time.earlier loss <;> simp [early,later,List.mem_filter,h]

theorem splitVolume (t : Event) (b : Bond) (c s loss : Moment) (es : Tape) :
    volume b c (seen t s (early loss es)) + volume b c (seen t s (later loss es)) =
    volume b c (seen t s es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold early later seen at *
    cases h : e.time.earlier loss <;> cases k : atTime t s e <;>
      simp [h,k,volume] <;> omega

theorem splitTotal (t k c s loss es) :
    (credits t k c s (early loss es)).total + (credits t k c s (later loss es)).total =
    (credits t k c s es).total := by
  have i := splitVolume t (liability t k.interest) c s loss es
  have p := splitVolume t (liability t k.penalty) c s loss es
  have d := splitVolume t (liability t k.loss) c s loss es
  simp only [credits,Triple.total]
  omega

structure Account where
  before : Triple
  unusedBefore : Nat
  remaining : Triple
  unusedLater : Nat
  deriving DecidableEq, Repr

def applyEarly (d x : Triple) : Triple :=
  ⟨d.interest-x.interest,d.penalty-x.penalty,d.damage⟩

def post (use : PaymentUse) (d x y : Triple) :=
  let a := applyEarly d x
  let z := applyCash use a y
  Account.mk a (x.total-(d.total-a.total)) z (y.total-(a.total-z.total))

theorem protectedDamage (use d x y) : (post use d x y).before.damage=d.damage := by rfl

theorem accounting (use d x y) :
    let a := post use d x y
    a.before.total + (x.total-a.unusedBefore) = d.total ∧
    a.remaining.total + (y.total-a.unusedLater) = a.before.total ∧
    a.unusedBefore ≤ x.total ∧ a.unusedLater ≤ y.total := by
  have h := amounts (applyEarly d x) y
  have u : (recognized (applyEarly d x) y).total ≤ y.total := by
    simp only [recognized,Triple.total]
    split <;> split <;> split <;> omega
  have b : (applyEarly d x).total ≤ d.total ∧ d.total ≤ (applyEarly d x).total+x.total := by
    simp [applyEarly,Triple.total]; omega
  simp only [post]
  cases use
  case common => rw [h.1]; omega
  case earmarked =>
    have e : min (applyEarly d x).interest y.interest +
        min (applyEarly d x).penalty y.penalty + min (applyEarly d x).damage y.damage ≤ y.total := by
      simp [Triple.total]; omega
    rw [h.2]; omega

def toHarm (t : Event) (k : Keys) (c s : Moment) (e : Item Receipt) :=
  atTime t s e && e.time.through c &&
    (liability t k.loss).direct ⟨e.uid,e.deal,e.time,e.what.transfer⟩

theorem intended (t k c s e) :
    toHarm t k c s e=true ↔ t=e.what.event ∧ t.stamp.earlier e.time=true ∧
    e.time.through e.what.known=true ∧ e.what.known.through s=true ∧ e.time.through c=true ∧
    Qualifies (liability t k.loss) ⟨e.uid,e.deal,e.time,e.what.transfer⟩ := by
  simp [toHarm,atTime,direct_iff,and_assoc]

def timed (t : Event) (k : Keys) (c s loss : Moment) (es : Tape) :=
  es.all (fun e => !toHarm t k c s e || loss.through e.time)

theorem timed_iff (t k c s loss es) :
    timed t k c s loss es=true ↔
      (∀ e∈es, toHarm t k c s e=true → loss.through e.time=true) := by
  have a (x y : Bool) : (!x || y)=true ↔ (x=true → y=true) := by cases x <;> simp
  simp only [timed,List.all_eq_true,a]

def settle (t : Event) (k : Keys) (c s loss : Moment) (es : Tape)
    (r : Rule) (i p l : Nat) (use := PaymentUse.common) :=
  if sound t k && Trace.ordered es && loss.inside t.stamp c && c.through s && timed t k c s loss es then
    (base r i p l).map (fun d => post use d (credits t k c s (early loss es))
      (credits t k c s (later loss es)))
  else none

theorem settle_iff (t k c s loss es r i p l use z) :
    settle t k c s loss es r i p l use=some z ↔
      sound t k=true ∧ Trace.Admissible es ∧ loss.inside t.stamp c=true ∧ c.through s=true ∧
      (∀ e ∈ es, toHarm t k c s e=true → loss.through e.time=true) ∧
      ∃ d, base r i p l=some d ∧ post use d (credits t k c s (early loss es))
        (credits t k c s (later loss es))=z := by
  rw [settle,Defects.if_result]
  simp [timed_iff,Trace.ordered_iff,and_assoc]

theorem damageAt (t k c s loss es r i p l use z)
    (h : settle t k c s loss es r i p l use=some z) :
    z.before.damage=l-((if r=.penalty then 0 else i) + (if r=.interest then 0 else p)) := by
  obtain ⟨_,_,_,_,_,d,b,rfl⟩ := (settle_iff ..).mp h
  obtain ⟨_,amt,ir,pr⟩ := gross _ _ _ _ _ b
  rw [protectedDamage,amt,ir,pr]

theorem moneyAt (t k c s loss es r i p l use z)
    (h : settle t k c s loss es r i p l use=some z) :
    ∃ d, base r i p l=some d ∧
      z.remaining.total+(credits t k c s es).total=
        d.total+z.unusedBefore+z.unusedLater := by
  obtain ⟨_,_,_,_,_,d,b,rfl⟩ := (settle_iff ..).mp h
  refine ⟨d,b,?_⟩
  have a := accounting use d (credits t k c s (early loss es)) (credits t k c s (later loss es))
  have part := splitTotal t k c s loss es
  dsimp only at a
  omega
end Dogma.Overdue.Overlap.Dated
