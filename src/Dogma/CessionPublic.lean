import Dogma.WarningTrials
import EqDSurety
import Obligations.StatutoryTransfer
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
namespace Dogma.Cession.Public
open Life Life.Ledger Mixed Revision Integrated Compare.D

def specimen (x : Model.Input) (g : E.Grounds) (q : Path) : Comparison.Case :=
  ⟨"IV.6",x,{facts:=⟨fun _ => some ⟨0,0,g⟩,fun _ _ => none⟩},3,q,some q,none⟩

def publicEntry (t : Comparison.Case) :=
  ((Integrated.evaluate (Integrated.Tests.request t) Integrated.journal).map Report.answer).map
    (fun z => z.review t.source t.path)

theorem replay (t : Comparison.Case) :
    publicEntry t =
    ((Revision.evaluate t.input).mapError (fun e => Integrated.Error.history (.primary e))).map
      (fun z => z.review t.source t.path) := by
  rw [publicEntry,Integrated.projection (Integrated.Tests.request t) rfl,Integrated.Tests.same_input]

theorem lift {x : Model.Input} {g : E.Grounds} {q : Path} {a : Model.Answer}
    {l : Line} {c : Claim} (kind : q.pool = .credited)
    (fmt : validate (specimen x g q).input = none)
    (pr : principalInput x = x) (no : Notice.check x {} = .ok ())
    (bare : returns (specimen x g q).input = [])
    (success : Model.evaluate x = .ok a) (look : a.book.lookup 3 = some l)
    (support : E.status (E.onIssue (specimen x g q).input.evidence.facts l.event) q = .supported)
    (review : a.review 3 q = .ok c) (positive : 0 < c.limit - c.recovered) :
    publicEntry (specimen x g q) = .ok (.title c .missingTerm) := by
  let t := specimen x g q
  let z : Revision.Answer := ⟨a,t.input.evidence,visible x.raw,[],fun _ => {}⟩
  have ok : Revision.evaluate t.input = .ok z := by
    have sub : principalInput t.input.story = x := pr
    have off : t.input.offsets = {} := rfl
    unfold Revision.evaluate
    rw [show validate t.input = none from fmt]
    dsimp only
    rw [sub,success,off,no]
    simp only [show returns t.input = [] from bare,settle]
    rfl
  have res : E.query a.rules a.book 3 q = .ok c := by
    rw [(Model.graph .. |>.mp success).reading,← E.answer success,review]
  have final : z.review 3 q = .title c .missingTerm := by
    have chosen : t.input.evidence.select 3 q.pool = some q := by
      simp [t,specimen,Comparison.Case.input]
    have missing : t.input.evidence.facts.maturity 3 q = none := rfl
    have step : E.enforce (.evening a.h.asOf) none c = .missingTerm := by
      have pos : 0 < c.limit := Nat.lt_of_lt_of_le positive (Nat.sub_le _ _)
      simp [E.enforce,Claim.due,Nat.ne_of_gt positive,Nat.ne_of_gt pos]
    change E.status (E.onIssue t.input.evidence.facts l.event) q = .supported at support
    unfold Revision.Answer.review
    simp only [z,kind,beq_self_eq_true,if_true,E.assess,res,look,Option.map,Option.getD,support,
      not_true_eq_false,ne_eq,if_false,missing,E.readAt,step]
    rw [←kind,chosen];simp [step]
  change publicEntry t = _
  rw [replay t, ok];exact congrArg Except.ok final

def paid (n x : Nat) := specimen (caseP n x) {surety:=some true} .suretyRight

theorem surety (n x amount : Nat) (pn : 0 < n) (px : 0 < x) :
    publicEntry (paid n x) =
      .ok (.title ⟨3,.suretyRight,4,2,amount,0⟩ .missingTerm) ↔
      amount ≤ n ∧ amount ≤ x ∧ (amount = n ∨ amount = x) := by
  have eq : publicEntry (paid n x) =
      .ok (.title ⟨3,.suretyRight,4,2,min n x,0⟩ .missingTerm) := by
    refine lift rfl rfl rfl rfl rfl (pSuccess n x px)
      (show (answerP n x).book.lookup 3 = some (lineP n x) from rfl) rfl (reviewP n x pn px) ?_
    exact show 0 < min n x - 0 by omega
  rw [eq]; simp
  change min n x = amount ↔ amount ≤ n ∧ amount ≤ x ∧ (amount = n ∨ amount = x)
  omega

end Dogma.Cession.Public
