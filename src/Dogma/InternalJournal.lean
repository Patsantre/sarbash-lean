import Dogma.InternalIssue
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 22000
namespace Dogma.Assumption.Takeover.Internal
open Life Life.Ledger Revision Integrated Mixed Compare.D Cession.Public



def atIssue (n m : Nat) (g : E.Grounds) (v : Reading) (y : Nat) : Comparison.Case :=
  let q := path v y
  let b : E.Facts := ⟨fun i => if i=3 then some ⟨3,3,g⟩ else none,fun _ _ => none⟩
  ⟨"IV.12",caseN n m,{facts:=b},3,q,some q,none⟩

def response (n m : Nat) (g : E.Grounds) (v : Reading) (y : Nat) : E.Finding :=
  if v=.full ∧ m<n then .gap .notSoleFull else
  if E.status g (path v y)=.supported then .title (right v y) .missingTerm
  else .conditional (right v y) (E.status g (path v y))

theorem journal (n m g v y) (pos : 0<y) (bound : y≤m) (cap : m≤n) :
    publicEntry (atIssue n m g v y)=.ok (response n m g v y) := by
  have paidAmt := Nat.lt_of_lt_of_le pos bound
  let t := atIssue n m g v y
  let a := nAnswer n m
  let z : Revision.Answer := ⟨a,t.input.evidence,Life.visible t.input.story.raw,[],fun _ => {}⟩
  have check : Revision.evaluate t.input = .ok z := by
    unfold Revision.evaluate
    rw [show validate t.input = none from rfl]
    dsimp only
    rw [show principalInput t.input.story = caseN n m from rfl,nSuccess n m paidAmt,
      show t.input.offsets = {} from rfl,show Notice.check (caseN n m) {} = .ok () from rfl]
    simp only [show returns t.input = [] from rfl,Revision.settle]
    rfl
  have seen : E.onIssue t.input.evidence.facts (cashLine n m).event = g := rfl
  have chosen : t.input.evidence.select 3 (path v y).pool = some (path v y) := rfl
  have day : E.enforce (.evening a.h.asOf) none (right v y) = .missingTerm := by
    simp [E.enforce,right,Claim.due,Nat.ne_of_gt pos]
  have test : z.review 3 (path v y)=response n m g v y := by
    have actual := fresh n m v y paidAmt cap bound
    change E.query a.rules a.book 3 (path v y)=_ at actual
    unfold Revision.Answer.review
    simp only [show ((path v y).pool == .credited) = true from rfl, if_true,z,E.assess,
      actual,show a.book.lookup 3 = some (cashLine n m) from rfl,Option.map,Option.getD,
      seen,chosen,show t.input.evidence.facts.maturity 3 (path v y) = none from rfl,
      E.readAt,Option.bind,day,ne_eq,not_true_eq_false,if_false,response]
    by_cases short : v=.full ∧ m<n
    · simp [short]
    by_cases h : E.status g (path v y) = .supported <;> simp [short,h,day]
  change publicEntry t = _
  rw [replay t,check]
  exact congrArg Except.ok test

def inquire (x : Internal.Record) (t : Timing) (f : Facts) (v : Reading) (y : Nat) :=
  if proper x && supports x t f && decide (0<y ∧ y≤amount x) then
    (publicEntry (atIssue (face x) (amount x) (reasons x t f v) v y)).toOption
  else none

theorem reply (x t f v y r) :
    inquire x t f v y=some r ↔ Admissible x t f ∧ 0<y ∧ y≤amount x ∧
    response (face x) (amount x) (reasons x t f v) v y=r := by
  have ok : (proper x && supports x t f && decide (0<y ∧ y≤amount x))=true ↔
     Admissible x t f ∧ 0<y ∧ y≤amount x := by simp [Admissible,actual,linked]
  unfold inquire
  split
  · next h =>
    obtain ⟨⟨a,b⟩,j,u⟩ := ok.mp h
    have a' := a
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cap⟩ := a'
    rw [journal _ _ _ _ _ j u cap]
    simp [Except.toOption,a,b,Admissible,j,u]
  · next h =>
    constructor
    · intro e
      cases e
    rintro ⟨z,w,m,_⟩
    exact (h (ok.mpr ⟨z,w,m⟩)).elim

theorem comparison (x t f v y) :
    inquire x t f v y=some (.title (right v y) .missingTerm) ↔
    result x t f v=some (.claim y) := by
  rw [reply,entitlement]
  apply and_congr_right
  intro h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,le⟩ := h.1
  have terms : (v=.part ∨ amount x=face x) ↔ ¬(v=.full ∧ amount x<face x) := by
    cases v <;> simp <;> omega
  rw [terms]
  by_cases z : v=.full ∧ amount x<face x
  · simp [response,z]
  by_cases p : E.status (reasons x t f v) (path v y)=.supported <;> simp [response,z,p]
end Dogma.Assumption.Takeover.Internal
