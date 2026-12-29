import Dogma.AssumptionSecondary
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Dogma.Assumption.Cost
open Life Life.Ledger Revision Integrated Mixed Compare.D Cession.Public



def question (n x y : Nat) (g : E.Grounds) :=
  publicEntry (specimen (caseN n x) g (move y))

theorem outcome (n x y : Nat) (g : E.Grounds) (pos : 0 < y) (le : y ≤ x) (cap : x ≤ n) :
    question n x y g =
    let c : Claim := ⟨3,move y,3,2,y,0⟩
    .ok (if E.status g (move y) = .supported then E.Finding.title c .missingTerm
         else .conditional c (E.status g (move y))) := by
  have paid := Nat.lt_of_lt_of_le pos le
  let t := specimen (caseN n x) g (move y)
  let a := nAnswer n x
  let z : Revision.Answer := ⟨a,t.input.evidence,visible t.input.story.raw,[],fun _ => {}⟩
  have ok : Revision.evaluate t.input = .ok z := by
    unfold Revision.evaluate
    rw [show validate t.input = none from rfl]
    dsimp only
    rw [show principalInput t.input.story = caseN n x from rfl,nSuccess n x paid,
      show t.input.offsets = {} from rfl,show Notice.check (caseN n x) {} = .ok () from rfl]
    simp only [show returns t.input = [] from rfl,settle]
    rfl
  let c : Claim := ⟨3,move y,3,2,y,0⟩
  have actual : E.query a.rules a.book 3 (move y) = .ok c := by
    have main := nSuccess n x paid
    rw [show a.rules=(caseN n x).rules from (Model.graph .. |>.mp main).reading,← E.answer main]
    exact nPartial n x y paid cap le
  have seen : E.onIssue t.input.evidence.facts (cashLine n x).event = g := rfl
  have chosen : t.input.evidence.select 3 (move y).pool = some (move y) := rfl
  have day : E.enforce (.evening a.h.asOf) none c = .missingTerm := by
    simp [E.enforce,c,Claim.due,Nat.ne_of_gt pos]
  have check : z.review 3 (move y) =
      if E.status g (move y) = .supported then E.Finding.title c .missingTerm
      else .conditional c (E.status g (move y)) := by
    unfold Revision.Answer.review
    simp only [show ((move y).pool == .credited) = true from rfl, if_true,z,E.assess,
      actual,show a.book.lookup 3 = some (cashLine n x) from rfl,Option.map,Option.getD,
      seen,chosen,show t.input.evidence.facts.maturity 3 (move y) = none from rfl,E.readAt,
      Option.bind, day,ne_eq,not_true_eq_false,if_false]
    by_cases h : E.status g (move y) = .supported <;> simp [h,day]
  change publicEntry t = _
  rw [replay t,ok]
  exact congrArg Except.ok check

def Supported (g : E.Grounds) (y : Nat) :=
  g.transfer = .forD y false ∧ (∀ r, g.priority = some r → r = move y)

theorem grounds (g : E.Grounds) (y : Nat) :
    E.status g (move y) = .supported ↔ Supported g y := by
  cases g with
  | mk sh tr su ref pr =>
    cases tr <;> cases pr <;> simp [E.status,E.basis,Supported,move,Path.pool,Option.any]
    · intro; exact eq_comm
    · rename_i d b p
      by_cases h : y=d <;> cases b <;> by_cases j : Path.incomingRight y false=p <;> simp_all [Ne.symm]

theorem title_iff (n x y k : Nat) (g : E.Grounds) (pos : 0 < y) (le : y ≤ x) (cap : x ≤ n) :
    question n x y g = .ok (.title ⟨3,move y,3,2,k,0⟩ .missingTerm) ↔
      Supported g y ∧ k = y := by
  rw [outcome n x y g pos le cap,← grounds]
  by_cases a : E.status g (move y) = .supported <;> simp [a,eq_comm]

theorem balance (n x y k : Nat) (g : E.Grounds) (pos : 0 < y) (le : y ≤ x) (cap : x ≤ n)
    (got : question n x y g = .ok (.title ⟨3,move y,3,2,k,0⟩ .missingTerm)) :
    (nBook n x).remaining + k + (x-y) = n ∧ k ≤ x := by
  have amount := ((title_iff n x y k g pos le cap).mp got).2
  rw [(nFigures n x).2.1]
  subst k
  exact show n-x+y+(x-y)=n ∧ y ≤ x by omega
end Dogma.Assumption.Cost
