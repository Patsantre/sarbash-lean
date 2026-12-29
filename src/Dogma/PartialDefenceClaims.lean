import Dogma.PartialDefence
import Dogma.Origins



set_option autoImplicit false

namespace Dogma.Foreign.PartialDefence
open Actor PersonalOffer


structure Notice where
  reader : Person
  debt : Bond
  offer : Item Delivery
  whenKnown : Moment
  reason : Reason
  deriving Repr, DecidableEq




structure Pact where
  maker : Person
  client : Person
  object : Object
  units : Nat
  meeting : Origin.Assembly
  deriving Repr, DecidableEq

structure File where
  t : Tender
  cut : Moment
  answers : List (Item Response) := []
  news : List Notice := []
  contract : Option (Item Pact) := none
  deriving Repr, DecidableEq

def learned (v : Reading) (f : File) :=
  (grounds v f.t).filter fun a => f.news.any fun n =>
    n.reader == f.t.frame.principal.creditor && n.debt == f.t.frame.principal &&
    n.offer == f.t.frame.proposal && n.whenKnown.through f.t.frame.proposal.time &&
    n.reason == a

def Informed (v : Reading) (f : File) (a : Reason) : Prop :=
  Cause v f.t a ∧ ∃ n ∈ f.news,
    n.reader = f.t.frame.principal.creditor ∧ n.debt = f.t.frame.principal ∧
    n.offer = f.t.frame.proposal ∧ n.whenKnown.through f.t.frame.proposal.time = true ∧
    n.reason = a

theorem learned_iff (v f a) : a ∈ learned v f ↔ Informed v f a := by
  simp [learned, Informed, grounds_iff, List.mem_filter, List.any_eq_true, and_assoc]

theorem knowledge (v f) :
    (.order ∈ learned v f → Commissioned f.t.frame) ∧
    (.loss ∈ learned v f → ¬ Commissioned f.t.frame ∧
      ∃ h ∈ f.t.threats, Danger f.t.frame h) :=
  ⟨fun m => ((learned_iff ..).mp m).1, fun m => ((learned_iff ..).mp m).1⟩

def promise (p : Item Pact) : Bond :=
  ⟨p.uid,p.deal,p.uid,.agreement,p.what.maker,p.what.client,.doAct,p.what.object,p.what.units⟩

def action (p : Item Pact) : Origin.Action :=
  ⟨.bilateral p.what.meeting,false,false,0⟩



def supports (f : File) (p : Item Pact) :=
  let b := f.t.frame.principal
  let x := f.t.frame.proposal
  p.deal != b.deal && p.uid != b.source && p.uid != x.uid &&
  p.time.through f.cut && p.what.maker == x.what.giver &&
  p.what.client == b.creditor && p.what.meeting.draft == p.uid &&
  decide (0 < p.what.units) && Origin.introduction (action p) (promise p) &&
  (messages f.t f.cut).all (fun z => p.uid != z.uid &&
    (!instructs b x z || p.deal != z.what.internalDeal)) &&
  (f.answers.filter (fun a => a.time.through f.cut)).all (fun a => p.uid != a.uid)

def Independent (f : File) (p : Item Pact) : Prop :=
  let b := f.t.frame.principal
  let x := f.t.frame.proposal
  p.deal ≠ b.deal ∧ p.uid ≠ b.source ∧ p.uid ≠ x.uid ∧
  p.time.through f.cut = true ∧ p.what.maker = x.what.giver ∧
  p.what.client = b.creditor ∧ p.what.meeting.draft = p.uid ∧
  0 < p.what.units ∧ p.what.maker ≠ p.what.client ∧
  Origin.Agreed p.what.meeting ∧ p.what.maker ∈ p.what.meeting.people ∧
  p.what.client ∈ p.what.meeting.people ∧
  (∀ z ∈ messages f.t f.cut, p.uid ≠ z.uid ∧
    (Instruction b x z → p.deal ≠ z.what.internalDeal)) ∧
  ∀ a ∈ f.answers, a.time.through f.cut = true → p.uid ≠ a.uid

theorem supports_iff (f p) : supports f p = true ↔ Independent f p := by
  have imp (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
    cases a <;> simp
  simp only [supports, Independent, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    decide_eq_true_eq, Origin.intro_iff, Origin.Formation, action, Origin.CanChange,
    promise, List.all_eq_true, List.mem_filter, imp, instructions_iff, and_imp,
    and_assoc, true_and]

def separate (f : File) : Option Bond :=
  f.contract.bind fun p => if supports f p then some (promise p) else none

def Title (f : File) (b : Bond) :=
  ∃ p, f.contract = some p ∧ Independent f p ∧ b = promise p

theorem separate_iff (f b) : separate f = some b ↔ Title f b := by
  cases e : f.contract with
  | none => simp [separate, Title, e]
  | some p =>
    cases h : supports f p <;> simp [separate, Title, e, ← supports_iff, h]
    exact eq_comm

theorem title_parties (f b) (h : Title f b) :
    b.debtor = f.t.frame.proposal.what.giver ∧ b.creditor = f.t.frame.principal.creditor ∧
    b.deal ≠ f.t.frame.principal.deal ∧ b.basis = .agreement ∧ 0 < b.units := by
  obtain ⟨p,_,⟨d,_,_,_,m,c,_,n,_⟩,rfl⟩ := h
  exact ⟨m,c,d,rfl,n⟩



theorem formation (f p) (h : Independent f p) :
    Origin.applyAction (action p) none (.create (promise p)) =
      some (.established (promise p)) := by
  obtain ⟨_,_,_,_,_,_,_,n,d,k,m,c,_⟩ := h
  exact (Origin.action_iff ..).mpr ⟨⟨⟨d,k,m,c⟩,rfl⟩,n,rfl⟩

end Dogma.Foreign.PartialDefence
