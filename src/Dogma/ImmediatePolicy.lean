import Dogma.ImmediateLetter
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 3000
namespace Dogma.Repeat.Immediate.SeriesLink
open Life Life.Ledger Mixed Revision Integrated Common




inductive Basis where
  | atExpense | both | regressOnly
  deriving Repr, DecidableEq

structure Question where
  discharge : EventId
  costs : List Pair.Cost
  plan : Plan
  unit : Pair.Unit
  basis : Basis
  deriving Repr, DecidableEq

def form (q : Question) (l : Pair.Letter) : Series.File :=
  ⟨q.discharge,l,q.costs,q.plan,q.unit⟩

def missed (s : Packet) (l : Pair.Letter) (v : Trigger) :=
  (s.scope v).expired== .yes && !prompt l v

def Missed (s : Packet) (l : Pair.Letter) (v : Trigger) :=
  (s.scope v).expired=.yes ∧ prompt l v=false

theorem missed_iff (s l v) : missed s l v=true ↔ Missed s l v := by
  simp [missed,Missed]

theorem settled {s l} (p : Possible s l) (v) :
    (s.outcome v=.missed → Missed s l v) ∧
    (s.outcome v=.performed → ¬Missed s l v) := by
  refine ⟨fun h => ⟨((failure ..).mp h).1,noPrompt p v h⟩,?_⟩
  rintro h ⟨_,ref⟩
  rw [positive p v h] at ref
  contradiction

def gate (s : Packet) (q : Question) (l : Pair.Letter) :=
  let k := missed s l q.plan.notice.trigger
  Rights.mk (q.basis != .both || k) (q.basis == .atExpense || k)

def narrow (g p : Rights) := Rights.mk (p.refund && g.refund) (p.regress && g.regress)

def Grant (s : Packet) (q : Question) (l : Pair.Letter) (p y : Rights) :=
  (y.refund=true ↔ p.refund=true ∧
    (q.basis≠.both ∨ Missed s l q.plan.notice.trigger)) ∧
  (y.regress=true ↔ p.regress=true ∧
    (q.basis=.atExpense ∨ Missed s l q.plan.notice.trigger))

theorem narrow_iff (s q l p y) :
    narrow (gate s q l) p=y ↔ Grant s q l p y := by
  have gr (a b : Bool) : a=b ↔ (b=true ↔ a=true) := by cases a <;> cases b <;> decide
  obtain ⟨a,b⟩ := y
  rw [narrow,Rights.mk.injEq,gr _ a,gr _ b]
  simp [gate,Grant,missed_iff]

def covers (g : Rights) : Path → Bool
  | .refund => g.refund
  | .repeatRegress => g.regress
  | _ => false

def eligible (g : Rights) (h : Common.History) (q : Plan) :=
  (h.pick q.election).all (covers g)

theorem eligible_iff (g h q) : eligible g h q=true ↔
    ∀ p, h.pick q.election=some p →
      (p=.refund ∧ g.refund=true) ∨ (p=.repeatRegress ∧ g.regress=true) := by
  cases e : h.pick q.election with
  | none => simp [eligible,e,Option.all]
  | some p => cases p <;> simp [eligible,e,Option.all,covers]

theorem samePayment (g h r p) :
    Common.History.permitted h r (narrow g p)=
      (h.permitted r p && (h.pick r).all (covers g)) := by
  unfold Common.History.permitted
  cases h.pick r with
  | none => simp [Option.all]
  | some x =>
    cases x <;> simp [Option.all,covers,narrow,admissible]
    all_goals cases g.refund <;> cases g.regress <;> simp

theorem sameOutcome (g h q p) :
    assess h q (narrow g p) = if eligible g h q then assess h q p else .incompatible := by
  unfold assess
  rw [samePayment]
  unfold eligible
  cases (h.pick q.election).all (covers g) <;> simp

end Dogma.Repeat.Immediate.SeriesLink
