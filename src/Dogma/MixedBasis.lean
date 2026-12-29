import Dogma.MixedCredits




set_option autoImplicit false
namespace Dogma.Redress.Shared.Division.Basis
inductive Reading where | presumption | finding deriving Repr, DecidableEq
inductive Answer where | openIssue | fixed (q : Powers) deriving Repr, DecidableEq

def result (x : Hearing) := Fault.resolve .business .text x.file x.hearing
def enough (r : Reading) (x : Hearing) (q : Powers) :=
  r==Reading.presumption || q.jointAct==Motion.neither || byRisk x || result x==Fault.Result.culpable
def Eligible (r : Reading) (x : Hearing) (q : Powers) :=
  r=.presumption ∨ q.jointAct=.neither ∨ byRisk x=true ∨ result x=.culpable
def rule (r : Reading) (v : Policy) (x : Hearing) :=
  (hear v x).map (fun p => (p.1,if enough r x p.2 then Answer.fixed p.2 else .openIssue))
def pay (r : Reading) (v : Policy) (x : Hearing) (l : Limits) (c : Cut) (t : Moment) (ys : Money.Payments) :=
  (Money.collect v x l c t ys).filter (fun p => enough r x p.2.1)

theorem condition (r x q) : enough r x q=true ↔ Eligible r x q := by
  simp [enough,Eligible,or_assoc]
theorem fixed (r v x e q) : (e,Answer.fixed q)∈rule r v x ↔
    Witness x e ∧ powers v (byRisk x) x.assessment.facts e=q ∧ Eligible r x q := by
  constructor
  · intro h
    obtain ⟨⟨k,y⟩,g,c⟩ := List.mem_map.mp h
    cases u : enough r x y <;> simp [u] at c
    rcases c with ⟨rfl,rfl⟩
    exact ⟨((authority ..).mp g).1,((authority ..).mp g).2,(condition ..).mp u⟩
  rintro ⟨w,j,p⟩
  exact List.mem_map.mpr ⟨(e,q),(authority ..).mpr ⟨w,j⟩,by simp [(condition ..).mpr p]⟩

theorem unanswered (r v x e) : (e,Answer.openIssue)∈rule r v x ↔
    Witness x e ∧ ¬Eligible r x (powers v (byRisk x) x.assessment.facts e) := by
  constructor
  · intro h
    obtain ⟨⟨k,y⟩,g,c⟩ := List.mem_map.mp h
    cases u : enough r x y <;> simp [u] at c
    subst k
    obtain ⟨w,d⟩ := (authority ..).mp g
    exact ⟨w,by simp [d,←condition,u]⟩
  rintro ⟨w,n⟩
  exact List.mem_map.mpr ⟨(e,_),(authority ..).mpr ⟨w,rfl⟩,by simp [condition,n]⟩

theorem receipt (r v x l c t ys e q z) : (e,q,z)∈pay r v x l c t ys ↔
    (e,Answer.fixed q)∈rule r v x ∧ Money.Admissible x t ys ∧
    DivisionOf q l x.loss.units c ∧ ∃ n,Received (Money.debt x) t ys n ∧ Money.amount x c n=z := by
  simp only [pay,List.mem_filter,Money.record,condition,fixed]
  exact ⟨fun ⟨⟨a,w,d,c,p⟩,f⟩ => ⟨⟨w,d,f⟩,a,c,p⟩,fun ⟨⟨w,d,f⟩,a,c,p⟩ => ⟨⟨a,w,d,c,p⟩,f⟩⟩

theorem established (v x l c t ys e q z) (h : (e,q,z)∈pay .finding v x l c t ys)
    (m : q.jointAct≠.neither) (u : byRisk x=false) :
    result x=.culpable ∧ e.breach=true ∧ x.assessment.facts.debtorCaused=true ∧
      x.assessment.facts.creditorCaused=true := by
  obtain ⟨_,rfl,b⟩ := (fixed ..).mp ((receipt ..).mp h).1
  rcases b with a|a|a|a
  · contradiction
  · exact (m a).elim
  · rw [u] at a; contradiction
  refine ⟨a,?_⟩
  by_cases g : joint x.assessment.facts e.breach=true
  · simp [joint] at g
    exact ⟨g.2,g.1⟩
  exact (m (by simp [powers,g])).elim

theorem pending (v x e) (h : Witness x e) (p : byRisk x=false)
    (b : result x=.burden) (k : joint x.assessment.facts e.breach=true) :
    (e,Answer.openIssue)∈rule .finding v x ∧
    (e,Answer.fixed ⟨.must,x.assessment.facts.grewThroughCreditor && e.growth,
        (powers v (byRisk x) x.assessment.facts e).mitigation⟩)∈rule .presumption v x ∧
    ∀ l c t ys q z,(e,q,z)∉pay .finding v x l c t ys := by
  have n : ¬Eligible .finding x (powers v (byRisk x) x.assessment.facts e) := by
    simp [Eligible,b,p,powers,k]
  refine ⟨(unanswered ..).mpr ⟨h,n⟩,(fixed ..).mpr ⟨h,by simp [powers,k,p],.inl rfl⟩,?_⟩
  intro l c t ys q z g
  obtain ⟨_,d,i⟩ := (fixed ..).mp ((receipt ..).mp g).1
  exact n (d.symm ▸ i)
end Dogma.Redress.Shared.Division.Basis
