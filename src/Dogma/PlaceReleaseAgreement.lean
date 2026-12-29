import Dogma.PlaceReleaseEffects

set_option autoImplicit false

namespace Dogma.Redress.Release.PlaceRelease
open JointAnswer (Terms Report Pair Settled)




structure Review where
  prescribed : List Standard.Rule
  actual : Nat
  inspection : Quality.Report
  qualityIssue : Bool
  gradeAtDecision : Option Evidence
  delivery : Accepted.State
  terms : Option Terms
  joint : Report
  deriving Repr, DecidableEq

def review (v : Accepted.View) (i : Option Terms) (f : Accepted.File) (t : Moment) : Review :=
  ⟨f.order.atPlace,f.goods.place,Quality.inspect .alternative f.order f.goods,f.faulty,
   if Accepted.entered f t then some (grade f) else none,
   Accepted.Completion.title f.order f.goods f.faulty f.otherGround t,i,study v i f t⟩

theorem proper_iff (v i f t) :
    (review v i f t).delivery = .ended ↔
    f.otherGround = false ∧ f.goods.act.time.through t = true ∧ Accepted.Proper f := by
  rw [eq_comm]
  simpa [Accepted.Completion.read,review] using Accepted.Completion.direct f t

theorem acceptance_iff (v s f t p) :
    p ∈ (review v (some s) f t).joint.cases ∧ p.act.finalReceipt = true ↔
    Together v s f t p ∧ p.act.finalReceipt = true ∧
      (review v (some s) f t).gradeAtDecision = some .no ∧
      (review v (some s) f t).delivery ≠ .ended ∧
      (review v (some s) f t).inspection.receipt = true := by
  change p ∈ (study v (some s) f t).cases ∧ _ ↔ _
  rw [study_iff]
  constructor
  · rintro ⟨law,r⟩
    have h := law.1
    refine ⟨law,r,?_,?_,h.1.2.2.1⟩
    · simp [review,(Accepted.entered_iff ..).mpr h.1,(grade_no_iff ..).mpr h.2.2.1]
    · exact fun g => improper f t h.1 h.2.2.1 ((proper_iff ..).mp g).2.2
  · exact fun a => ⟨a.1,a.2.1⟩



theorem choices_iff (v s f t r b) :
    (∃ p ∈ (study v (some s) f t).cases, p.act.finalReceipt = r ∧ p.paymentReleases = b) ↔
    Eligible s f t ∧ f.decision.what.finalReceipt.allows r = true ∧
      ∃ e, s.scope.allows e = true ∧ (b = true ↔ s.rule = .replace ∧ Settled s f ∧ e = true) := by
  constructor
  · rintro ⟨p,m,rfl,rfl⟩
    obtain ⟨h,law,k⟩ := (study_iff ..).mp m
    exact ⟨h,law.2.1,k⟩
  · rintro ⟨h,hr,e,he,g⟩
    have m := realizes v s f t r e h hr he
    exact ⟨⟨(scenario v s f r e).act,b⟩,(study_iff ..).mpr
      ⟨h,((study_iff ..).mp m).2.1,e,he,g⟩,rfl,rfl⟩

theorem independentUnknown (v s f t) (h : Eligible s f t)
    (hr : f.decision.what.finalReceipt = .unknown) (he : s.scope = .unknown)
    (rule : s.rule = .replace) (full : Settled s f) (r b : Bool) :
    ∃ p ∈ (study v (some s) f t).cases, p.act.finalReceipt = r ∧ p.paymentReleases = b := by
  rw [choices_iff]
  exact ⟨h,by rw [hr]; rfl,b,by rw [he]; rfl,by simp [rule,full]⟩






structure Pattern where
  wrongPlace : Bool
  late : Bool
  poorQuality : Bool
  deriving Repr, DecidableEq

structure Pact where
  existsForParties : Evidence
  deal : Deal
  debt : Key
  patterns : List Pattern
  penalty : Nat
  damages : Nat
  deriving Repr, DecidableEq

def Pact.scope (c : Pact) (f : Accepted.File) :=
  Evidence.conclude (place f).options fun ok =>
    c.deal == f.order.claim.deal && c.debt == f.order.claim.key &&
    decide (Pattern.mk (!ok) (Accepted.late f) f.faulty ∈ c.patterns)

theorem scope_iff (c : Pact) (f : Accepted.File) :
    (c.scope f).allows true = true ↔
    c.deal = f.order.claim.deal ∧ c.debt = f.order.claim.key ∧
      ∃ ok, (place f).allows ok = true ∧
        Pattern.mk (!ok) (Accepted.late f) f.faulty ∈ c.patterns := by
  simp only [Pact.scope,Evidence.conclude_iff,Evidence.option_iff,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq]
  exact ⟨fun ⟨o,m,⟨d,k⟩,p⟩ => ⟨d,k,o,m,p⟩,fun ⟨d,k,o,m,p⟩ => ⟨o,m,⟨d,k⟩,p⟩⟩

def Pact.terms (c : Pact) (f : Accepted.File) (existsPact : Bool) : Terms :=
  ⟨if existsPact then .replace else .usual,
   if existsPact then c.scope f else .no,c.penalty,c.damages⟩



def inquire (v : Accepted.View) (c : Pact) (f : Accepted.File) (t : Moment) :=
  c.existsForParties.options.map fun a => review v (some (c.terms f a)) f t

theorem inquiry_iff (v c f t w) :
    w ∈ inquire v c f t ↔ ∃ a, c.existsForParties.allows a = true ∧
      review v (some (c.terms f a)) f t = w := by
  simp only [inquire,List.mem_map,Evidence.option_iff]

theorem agreement_iff (v c f t) :
    (∃ w ∈ inquire v c f t, ∃ p ∈ w.joint.cases, p.paymentReleases = true) ↔
    c.existsForParties.allows true = true ∧ Eligible (c.terms f true) f t ∧
    Settled (c.terms f true) f ∧ c.deal = f.order.claim.deal ∧ c.debt = f.order.claim.key ∧
    ∃ ok, (place f).allows ok = true ∧
      Pattern.mk (!ok) (Accepted.late f) f.faulty ∈ c.patterns := by
  rw [← scope_iff]
  constructor
  · rintro ⟨w,m,g⟩
    obtain ⟨a,ha,rfl⟩ := (inquiry_iff ..).mp m
    obtain ⟨h,r,k,e⟩ := (replacement v (c.terms f a) f t).mp g
    cases a
    · contradiction
    · exact ⟨ha,h,k,e⟩
  · rintro ⟨ha,h,k,e⟩
    exact ⟨_,(inquiry_iff ..).mpr ⟨true,ha,rfl⟩,(replacement v (c.terms f true) f t).mpr
      ⟨h,rfl,k,e⟩⟩




def Review.mayEnd (w : Review) :=
  w.delivery == Accepted.State.ended || w.joint.cases.any (fun p => p.obligation == Accepted.State.ended)

theorem final_iff (v i f t) :
    (review v i f t).mayEnd = true ↔
      (f.otherGround = false ∧ f.goods.act.time.through t = true ∧ Accepted.Proper f) ∨
      ∃ s, i = some s ∧ Eligible s f t ∧
        ((f.decision.what.finalReceipt.allows true = true ∧
          (v = .acceptance ∨ v = .qualitySurvives ∧ f.faulty = false)) ∨
         (s.rule = .replace ∧ Settled s f ∧ s.scope.allows true = true)) := by
  simp only [Review.mayEnd,Bool.or_eq_true,beq_iff_eq,proper_iff,List.any_eq_true]
  apply or_congr_right
  cases i with
  | none => simp [review,study]
  | some s => simp [review,canEnd]

end Dogma.Redress.Release.PlaceRelease
