import Dogma.ProfitChance




set_option autoImplicit false
namespace Dogma.Injury.Preparation

structure Sample where
  subject : Bond
  project : Project
  bundle : List Action
  assessed : Moment
  worlds : List Situation
  deriving DecidableEq

def fits (f : Case) (s : Sample) :=
  review f && decide (s.subject=f.debt) && decide (s.project=f.project) &&
    s.assessed.through f.cut && decide (s.worlds≠[]) && decide (s.bundle≠[]) &&
    once (s.bundle.map Action.uid) &&
    s.bundle.all (fun a => decide (a ∈ active f) && a.known.through s.assessed) &&
    (active f).all fun a => decide (a ∈ s.bundle)

def Fits (f : Case) (s : Sample) :=
  Reviewed f ∧ s.subject=f.debt ∧ s.project=f.project ∧
    s.assessed.through f.cut=true ∧ s.worlds≠[] ∧ s.bundle≠[] ∧
    Distinct (s.bundle.map Action.uid) ∧
    (∀ a ∈ s.bundle, (Scope f a ∧ a.aimed=.yes) ∧ a.known.through s.assessed=true) ∧
    ∀ a, Scope f a ∧ a.aimed=.yes → a ∈ s.bundle

theorem fits_iff (f s) : fits f s=true ↔ Fits f s := by
  simp only [fits,Fits,Bool.and_eq_true,review_iff,beq_iff_eq,decide_eq_true_eq,
    once_iff,List.all_eq_true,active_iff,and_assoc]

def stronger (f : Case) (s : Sample) : Option Bool :=
  if fits f s then some (decide (wins false s.worlds < wins true s.worlds)) else none

theorem strengthens (f s) : stronger f s=some true ↔ Fits f s ∧ losses s.worlds < gains s.worlds := by
  simp [stronger,Defects.if_result,fits_iff,improved]

theorem otherwise (f s) : stronger f s=some false ↔ Fits f s ∧ gains s.worlds ≤ losses s.worlds := by
  simp [stronger,Defects.if_result,fits_iff,improved]

theorem none_iff (f s) : stronger f s=none ↔ ¬Fits f s := by
  rw [← fits_iff]
  cases h : fits f s <;> simp [stronger,h]

theorem sameActions (f s) (h : Fits f s) (a) :
    a ∈ s.bundle ↔ ∃ n ∈ received f, n.action=a := by
  obtain ⟨r,_,_,_,_,_,_,all,back⟩ := h
  rw [considers f ((review_iff f).mpr r)]
  exact ⟨fun m => (all _ m).1,back a⟩

def evaluated (f : Case) (p : Production.Supply.File) :=
  if review f && decide (p.duty=f.debt) && decide (f.project=.plant p.job) && p.seen==f.cut && p.due==f.untilTime
    then some (received f,Production.Supply.atDate p) else none

theorem evaluated_iff (f p ns cost) :
    evaluated f p=some (ns,cost) ↔ Reviewed f ∧
    p.duty=f.debt ∧ f.project=.plant p.job ∧ p.seen=f.cut ∧ p.due=f.untilTime ∧ received f=ns ∧
    Production.Supply.atDate p=cost := by
  simp [evaluated,Defects.if_result,review_iff,and_assoc]

theorem necessity (f p ns cost) (h : evaluated f p=some (ns,cost)) (a) :
    (∃ n ∈ ns, n.action=a) ↔ Scope f a ∧ a.aimed=.yes := by
  obtain ⟨r,_,_,_,_,rfl,_⟩ := (evaluated_iff ..).mp h
  exact considers f ((review_iff ..).mpr r) a

theorem production (f p ns n) :
    evaluated f p=some (ns,some n) ↔
    let q := {p with delivery:=Production.Supply.visible p.seen p.delivery}
    Reviewed f ∧ p.duty=f.debt ∧ f.project=.plant p.job ∧ p.seen=f.cut ∧ p.due=f.untilTime ∧ received f=ns ∧
    Production.Supply.good q=true ∧ Received q.duty q.due q.delivery 0 ∧
    Production.Supply.difference q=true ∧ q.tradeKnown.through q.seen=true ∧
    Production.Plan.Covers q.seen q.pact (Production.Supply.resources q) q.job q.switches ∧
    Value.reaches q.ordinary n ∧ ∀ k, Value.reaches q.ordinary k → n≤k := by
  simp only [evaluated_iff,Production.Supply.atDate,Production.Supply.occasion]

end Dogma.Injury.Preparation
