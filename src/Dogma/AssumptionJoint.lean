import Dogma.AssumptionRanking
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 26000
namespace Dogma.Assumption.Cost.Both
open Life Life.Ledger Revision Integrated Mixed Compare.D Cession.Public




def main (b : Bool) := {full with path:=.incomingRight 100 b}

def eligible (b : Bool) (g : E.Grounds) (p : Path) :=
  (p==(main b).path || p==half.path) && decide (E.basis g p=.supported) &&
    g.priority.all (fun r => p==r)

def report (b : Bool) (g : E.Grounds) (p : Path) :=
  (Integrated.evaluate (Tests.request (specimen (caseN 100 100) g p))).map fun r =>
    (r.answer.review 3 (main b).path,r.answer.review 3 half.path)

def decide (b : Bool) (g : E.Grounds) (p : Path) :=
  if eligible b g p then some (report b g p) else none

theorem prior (g p) : decide true g p=joint g p := rfl

def inspect (g : E.Grounds) (p : Path) (other : Claim) :=
  if E.status g other.path ≠ .supported then E.Finding.conditional other (E.status g other.path)
  else if (some p : Option Path) ≠ some other.path then E.Finding.alternative other
  else E.Finding.title other .missingTerm

theorem direct (b g p) : report b g p =
    ((Revision.evaluate (specimen (caseN 100 100) g p).input).mapError
      (fun e => Integrated.Error.history (.primary e))).map
      (fun z => (z.review 3 (main b).path,z.review 3 half.path)) := by
  let t := specimen (caseN 100 100) g p
  have h := Integrated.projection (Tests.request t) rfl
  rw [Tests.same_input] at h
  change ((Integrated.evaluate (Tests.request t)).map fun z =>
    (z.answer.review 3 (main b).path,z.answer.review 3 half.path)) = _
  rw [← h]
  cases Integrated.evaluate (Tests.request t) <;> rfl

theorem evaluated (b g p) (allowed : p=(main b).path ∨ p=half.path) :
    report b g p=.ok (inspect g p (main b),inspect g p half) := by
  let t := specimen (caseN 100 100) g p
  let a := nAnswer 100 100
  let z : Revision.Answer := ⟨a,t.input.evidence,visible t.input.story.raw,[],fun _ => {}⟩
  have ok : Revision.evaluate t.input=.ok z := by
    unfold Revision.evaluate
    rw [show validate t.input = none from rfl]
    dsimp only
    rw [show principalInput t.input.story = caseN 100 100 from rfl,nSuccess 100 100 (by decide),
      show t.input.offsets = {} from rfl,show Notice.check (caseN 100 100) {} = .ok () from rfl]
    simp only [show returns t.input = [] from rfl,Revision.settle]
    rfl
  rw [direct,ok]
  have review (q : Claim) (side : q=main b ∨ q=half) :
      z.review 3 q.path=inspect g p q := by
    have e : E.query a.rules a.book 3 q.path=.ok q := by rcases side with rfl|rfl <;> cases b <;> rfl
    have seen : E.onIssue t.input.evidence.facts (cashLine 100 100).event = g := rfl
    have chosen : t.input.evidence.select 3 q.path.pool = some p := by
      rcases side with rfl|rfl <;> rcases allowed with rfl|rfl <;> rfl
    have th : E.enforce (.evening a.h.asOf) none q = .missingTerm := by rcases side with rfl|rfl <;> rfl
    have pool : (q.path.pool == .credited)=true := by rcases side with rfl|rfl <;> rfl
    unfold Revision.Answer.review
    simp only [pool,if_true,z,E.assess,e,show a.book.lookup 3 = some (cashLine 100 100) from rfl,
      Option.map,Option.getD,seen,chosen,show t.input.evidence.facts.maturity 3 q.path=none from rfl,
      E.readAt,Option.bind,th,inspect]
  rw [← review _ (.inl rfl),← review _ (.inr rfl)]
  rfl

def other (g : E.Grounds) (q : Claim) :=
  if E.status g q.path ≠ .supported then E.Finding.conditional q (E.status g q.path)
  else E.Finding.alternative q

theorem either_iff (b g p out) :
    decide b g p=some out ↔ (∀ q, g.priority=some q → p=q) ∧
      ((p=(main b).path ∧ g.transfer=.forD 100 b ∧ out=.ok (.title (main b) .missingTerm,other g half)) ∨
       (p=half.path ∧ g.shares=.equal ∧ out=.ok (other g (main b),.title half .missingTerm))) := by
  have g1 : E.basis g (main b).path=.supported ↔ g.transfer=.forD 100 b := by
    cases e : g.transfer <;> simp [main,full,E.basis,e]
    simp [eq_comm]
  have g2 : E.basis g half.path=.supported ↔ g.shares=.equal := by
    cases e : g.shares <;> simp [half,E.basis,E.division,e]
  have okay (r : Path) (v : E.basis g r=.supported) (w : ∀ q, g.priority=some q → r=q) :
      E.status g r=.supported := by
    cases e : g.priority with
    | none => simp [E.status,v,e,Option.any]
    | some q =>
      have pq := w q e
      subst q
      simp [E.status,v,e,Option.any]
  have valid : eligible b g p=true ↔ (p=(main b).path ∨ p=half.path) ∧
      E.basis g p=.supported ∧ (∀ r, g.priority=some r → p=r) := by
    cases e : g.priority <;> simp [eligible,e,Option.all,and_assoc]
  have test : decide b g p=some out ↔ eligible b g p=true ∧ report b g p=out := by
    cases h : eligible b g p <;> simp [decide,h]
  rw [←g1,←g2,test,valid]
  have ne : (main b).path ≠ half.path := by simp [main,half]
  constructor
  · rintro ⟨⟨sel,h,k⟩,rfl⟩
    refine ⟨k,?_⟩
    have st := okay p h k
    rw [evaluated b g p sel]
    rcases sel with rfl|rfl
    · exact .inl ⟨rfl,h,by simp [inspect,other,st,ne]⟩
    · exact .inr ⟨rfl,h,by simp [inspect,other,st,Ne.symm ne]⟩
  · rintro ⟨k,⟨rfl,h,rfl⟩|⟨rfl,h,rfl⟩⟩
    · refine ⟨⟨.inl rfl,h,k⟩,?_⟩
      rw [evaluated _ _ _ (.inl rfl)]
      simp [inspect,other,okay _ h k,ne]
    · refine ⟨⟨.inr rfl,h,k⟩,?_⟩
      rw [evaluated _ _ _ (.inr rfl)]
      simp [inspect,other,okay _ h k,Ne.symm ne]

def gradual := {compete with transfer:=.forD 100 false}
theorem relaxed :
    joint gradual (main false).path=none ∧ joint gradual full.path=none ∧
    decide false gradual (main false).path=some (.ok (.title (main false) .missingTerm,.alternative half)) ∧
    decide false gradual half.path=some (.ok (.alternative (main false),.title half .missingTerm)) ∧
    decide false compete half.path=some (.ok (.conditional (main false) .otherTerms,.title half .missingTerm)) := by
  rw [either_iff,either_iff,either_iff]
  exact ⟨rfl,rfl,⟨(fun _ h => by cases h),.inl ⟨rfl,rfl,rfl⟩⟩,
    ⟨(fun _ h => by cases h),.inr ⟨rfl,rfl,rfl⟩⟩,⟨(fun _ h => by cases h),.inr ⟨rfl,rfl,rfl⟩⟩⟩
end Dogma.Assumption.Cost.Both
