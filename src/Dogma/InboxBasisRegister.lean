import Dogma.InboxBasisCash
set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 20000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)






def provisional (i : Integrated.Request) (a : Model.Answer) (b : Accounts) :=
  let t := i.input.story.raw
  let p := i.input.story.rules
  let z : Revision.Answer := ⟨a,i.input.evidence,Life.visible t,(returns i.input).bind (marks p),b⟩
  let l : DerivedReturn.Report := ⟨z,t.terms,p,DerivedReturn.observed t.asOf i.payouts⟩
  let rs := FilingReview.payments i.input
  let ds := i.visibleDocs
  Integrated.Report.mk l (PlanCheck.diagnose z) (ProposalCheck.rows i.base.offers z) rs
    (ds.map (Integrated.entry l rs ds))

def keep {α : Type} (ok : Bool) (x : α) := if ok then some x else none

theorem keep_iff {α : Type} (ok) (x y : α) : keep ok x=some y ↔ ok=true ∧ y=x := by
  cases ok <;> simp [keep,eq_comm]

def sound (i : Integrated.Request) (z : Integrated.Report) :=
  let j := principalInput i.input.story
  let t := i.input.story.raw
  i.base.offers.isEmpty && (Revision.validate i.input).isNone &&
    (Notice.check j i.input.offsets).toOption.isSome &&
    (DerivedReturn.checkRows (DerivedReturn.slot i.input) [] i.payouts).isNone &&
    (DerivedReturn.checkRows
      (DerivedReturn.permit t.terms i.input.story.rules (Life.visible t)) []
      (DerivedReturn.observed t.asOf i.payouts)).isNone && z.filingsOK

def Safeguards (i : Integrated.Request) (z : Integrated.Report) :=
  let j := principalInput i.input.story
  let t := i.input.story.raw
  i.base.offers=[] ∧ Revision.validate i.input=none ∧ Notice.check j i.input.offsets=.ok () ∧
  DerivedReturn.checkRows (DerivedReturn.slot i.input) [] i.payouts=none ∧
  DerivedReturn.checkRows (DerivedReturn.permit t.terms i.input.story.rules (Life.visible t)) []
    (DerivedReturn.observed t.asOf i.payouts)=none ∧
  ∀ r ∈ z.documents, r.row.valid FilingReview.Mode.checkBalance=true

theorem sound_iff (i z) : sound i z=true ↔ Safeguards i z := by
  have empt {α : Type} (x : List α) : x.isEmpty=true ↔ x=[] := by cases x <;> simp [List.isEmpty]
  have nn {α : Type} (x : Option α) : x.isNone=true ↔ x=none := by cases x <;> simp
  have checked (x : Except Notice.Problem Unit) : x.toOption.isSome=true ↔ x=.ok () := by
    cases x <;> simp [Except.toOption]
  simp only [sound,Safeguards,Bool.and_eq_true,empt,nn,checked,
    Integrated.Report.filingsOK,List.all_eq_true,and_assoc]

def capture (i : Integrated.Request) := do
  let a ← (Model.evaluate (principalInput i.input.story)).toOption
  let b ← account a i.input.story.rules (fun _ => {}) (returns i.input)
  let z := provisional i a b
  keep (sound i z) z

def Physical (i : Integrated.Request) (z : Integrated.Report) :=
  ∃ a b, Model.evaluate (principalInput i.input.story)=.ok a ∧
    PostedAll a i.input.story.rules (fun _ => {}) (returns i.input) b ∧
    z=provisional i a b ∧ Safeguards i z

theorem capture_iff (i z) : capture i=some z ↔ Physical i z := by
  simp only [capture,bind,Option.bind_eq_some,toOption_iff,account_iff,keep_iff,sound_iff]
  constructor
  · rintro ⟨a,u,b,v,k,rfl⟩
    exact ⟨a,b,u,v,rfl,k⟩
  · rintro ⟨a,b,u,v,rfl,k⟩
    exact ⟨a,u,b,v,k,rfl⟩



inductive Stamp where
  | certified
  | conditional (payment : EventId) (why : E.Status)
  deriving DecidableEq, Repr

def ledger (v : Reading) (i : Integrated.Request) : Option (Stamp × Integrated.Report) :=
  match Integrated.evaluate i strict with
  | .ok z => some (.certified,z)
  | .error (.history (.primary (.recovery n (.condition w)))) =>
    match v with
    | .shared => none
    | .separate => (capture i).map fun z => (.conditional n w,z)
  | _ => none

def Observed (v : Reading) (i : Integrated.Request) (d : Stamp) (z : Integrated.Report) : Prop :=
  match d with
  | .certified => Integrated.Recorded i z ∧ z.passes strict=true
  | .conditional n w => v=.separate ∧
    Integrated.evaluate i strict=.error (.history (.primary (.recovery n (.condition w)))) ∧
    Physical i z

theorem ledger_iff (v i d z) : ledger v i=some (d,z) ↔ Observed v i d z := by
  cases d with
  | certified =>
    rw [Observed,← Integrated.graph]
    unfold ledger
    split
    · next g => simp [g]
    · next k t g => cases v <;> cases capture i <;> simp [g]
    · next f yes _ => simp;exact yes z
  | conditional n w =>
    rw [Observed,← capture_iff]
    unfold ledger
    split
    · next g => simp [g]
    · next k t g =>
      cases v <;> cases c : capture i <;> simp [g,c,and_assoc]
    · next f _ g => simp;exact fun _ e _ => g n w e


end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
