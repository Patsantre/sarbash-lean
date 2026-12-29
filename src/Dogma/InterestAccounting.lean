import Dogma.IndependentInterest
set_option autoImplicit false
set_option maxHeartbeats 3700000
namespace Dogma.Overdue.OneBreach
open Redress.Fault.Trials (day)
open Overlap.Dated

theorem rightTime (n ask x h ps u r a)
    (m : (r,a)∈(review n ask x h ps u).options) :
    Trace.Admissible ps ∧ timed incident keys ⟨n,9⟩ (day 7) (losses (consider n h).2).1 ps=true := by
  change (r,a) ∈ account n ask x (losses (consider n h).2) ps u at m
  unfold account at m
  split at m
  · obtain ⟨_,ok⟩ := (inDocket ..).mp m
    obtain ⟨_,ord,_,_,v,_⟩ := (Overlap.Dated.settle_iff ..).mp ok
    exact ⟨ord,(timed_iff ..).mpr v⟩
  · contradiction

theorem available (n ask x h ps u) :
    (review n ask x h ps u).calculation=.available ↔ (review n ask x h ps u).options≠[] := by
  change explain n _ ps (review n ask x h ps u).options=.available ↔ _
  cases g : (review n ask x h ps u).options with
  | nil =>
    cases p : Trace.ordered ps <;>
      cases q : timed incident keys ⟨n,9⟩ (day 7) (losses (consider n h).2).1 ps <;>
      simp [explain,List.isEmpty,p,q]
  | cons k ks =>
    obtain ⟨r,a⟩ := k
    have mem : (r,a) ∈ (review n ask x h ps u).options := by rw [g];simp
    obtain ⟨ord,s⟩ := rightTime _ _ _ _ _ _ _ _ mem
    simp [explain,List.isEmpty,(Trace.ordered_iff ..).mpr ord,s]

theorem tooSoon (n ask x h ps u) :
    (review n ask x h ps u).calculation=.earlyLossPayment ↔
      Trace.Admissible ps ∧ ∃ e ∈ ps, toHarm incident keys ⟨n,9⟩ (day 7) e=true ∧
        e.time.earlier (losses (consider n h).2).1=true := by
  have d (a b : Moment) : (a.through b≠true) ↔ b.earlier a=true := by
    simp only [Ne,Moment.through_iff,Moment.before_iff]; omega
  have eq : (∃ e ∈ ps, toHarm incident keys ⟨n,9⟩ (day 7) e=true ∧
          e.time.earlier (losses (consider n h).2).1=true) ↔
        timed incident keys ⟨n,9⟩ (day 7) (losses (consider n h).2).1 ps=false := by
    rw [←Bool.not_eq_true,timed_iff]
    constructor
    · rintro ⟨e,m,b,a⟩ f
      exact (d ..).mpr a (f e m b)
    intro k
    apply Classical.byContradiction
    intro l
    exact k (fun e m b => Classical.byContradiction fun p =>
      l ⟨e,m,b,(d ..).mp p⟩)
  rw [eq,←Trace.ordered_iff]
  cases p : Trace.ordered ps <;>
    cases q : timed incident keys ⟨n,9⟩ (day 7) (losses (consider n h).2).1 ps <;>
    simp [review,explain,p,q]
  split <;> simp

def earlySeven := {toLoss with time:=⟨3,2⟩}
def wrongSide := {earlySeven with what:={earlySeven.what with
  transfer:={earlySeven.what.transfer with recipient:=39}}}
def report (es : Tape) (h := hurt) :=
  let r := review 4 true keep (some h) es
  (r.damage,r.calculation,r.options.map (·.2.remaining.total))

theorem reports :
    report [earlySeven]=(.established,.earlyLossPayment,[]) ∧
    report [wrongSide]=(.established,.available,[19]) ∧
    report [{earlySeven with what:={earlySeven.what with known:=day 8}}]=(.established,.available,[19]) ∧
    report [{earlySeven with time:=day 4}]=(.established,.available,[12]) ∧
    report [toLoss]=(.established,.available,[12]) ∧
    report [toLoss,toLoss]=(.established,.badTape,[]) ∧
    report [] {hurt with cause:=false}=(.unproved,.available,[2]) ∧
    report [] {hurt with known:=day 8}=(.separate,.available,[2]) ∧
    (review 5 true keep (some hurt) []).calculation=.noCalculation := by
  repeat' first | apply And.intro | rfl

end Dogma.Overdue.OneBreach
