import Dogma.LateMoneyLedger
set_option autoImplicit false
namespace Dogma.Redress.Release.JointAnswer




def fromMoney (s : Terms) (f : Accepted.File) :=
  released .both .distinct (accountFile s f) f.decision.time (intoLedger f)

def Settled (s : Terms) (f : Accepted.File) :=
  0 < s.penalty + s.damages ∧
  s.penalty ≤ Accepted.total (Accepted.parts f f.decision.time .penalty) ∧
  s.damages ≤ Accepted.total (Accepted.parts f f.decision.time .damages)

theorem settled_iff (s f) : whole .both .distinct (book s f) = true ↔ Settled s f := by
  rw [exactMoney]
  simp [whole,paid,Settled]

theorem cause (s f t) (h : Accepted.Frame f t) (b : Bool) :
    (fromMoney s f).allows b = true ↔
    ∃ e, s.scope.allows e = true ∧
      (b = true ↔ s.rule = .replace ∧ Settled s f ∧ e = true) := by
  rw [fromMoney, versions, and_iff_right (permitted s f t h)]
  have g : ordinary (accountFile s f).arrangement (accountFile s f).incident
      (accountFile s f).main = (s.rule == Rule.replace) := by
    simp [ordinary,accountFile,saleWithFault]
  rw [g]
  change (∃ e, s.scope.allows e = true ∧
    ((s.rule == Rule.replace) && whole .both .distinct (book s f) && e) = b) ↔ _
  refine exists_congr fun e => and_congr_right fun _ => ?_
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, settled_iff, and_assoc]
  apply iff_comm

theorem usual (s f t) (h : Accepted.Frame f t) (u : s.rule ≠ .replace)
    (a : s.scope ≠ .conflict) : fromMoney s f = .no := by
  have no := cause s f t h true
  have yes := cause s f t h false
  have ex : ∃ e, s.scope.allows e = true := by
    cases e : s.scope <;> simp [e,Evidence.allows] at * <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩
  have neg : (fromMoney s f).allows false = true := by
    obtain ⟨e,q⟩ := ex
    exact yes.mpr ⟨e,q,by simp [u]⟩
  have pos : ¬(fromMoney s f).allows true = true := by
    rw [no]
    simp [u]
  cases g : fromMoney s f <;> simp [g,Evidence.allows] at neg pos ⊢

inductive Check where
  | premature | malformed | otherGround | outside | missingAssessment
  | mismatched | contradiction | ok
  deriving Repr, DecidableEq

def check (s : Option Terms) (f : Accepted.File) (t : Moment) : Check :=
  if !f.decision.time.through t then .premature
  else if !Accepted.entered f t then .malformed
  else if f.otherGround then .otherGround
  else if !(Accepted.late f || f.faulty) then .outside
  else match s with
    | none => .missingAssessment
    | some x =>
      if !compatible x f then .mismatched
      else if x.scope == .conflict || f.decision.what.finalReceipt == .conflict
        then .contradiction
      else .ok

def Admitted (s : Terms) (f : Accepted.File) (t : Moment) :=
  Accepted.Frame f t ∧ f.otherGround = false ∧
    (f.order.due.earlier f.goods.act.time = true ∨ f.faulty = true) ∧
    Specified s f ∧ s.scope ≠ .conflict ∧ f.decision.what.finalReceipt ≠ .conflict

theorem check_iff (s f t) : check (some s) f t = .ok ↔ Admitted s f t := by
  have through (h : Accepted.Frame f t) : f.decision.time.through t = true := by
    obtain ⟨_,_,_,_,_,_,_,_,_,b,_⟩ := h
    exact b
  constructor
  · intro h
    simp only [check,Accepted.late] at h
    repeat' first | contradiction | split at h
    all_goals simp_all [Admitted,Accepted.entered_iff,compatible_iff,Bool.or_eq_true]
    cases u : f.order.due.earlier f.goods.act.time <;> simp_all
  · rintro ⟨a,b,c,d,e,g⟩
    rw [← Bool.or_eq_true] at c
    simp [check,through a,(Accepted.entered_iff ..).mpr a,b,Accepted.late,c,
      (compatible_iff ..).mpr d,e,g]

end Dogma.Redress.Release.JointAnswer
