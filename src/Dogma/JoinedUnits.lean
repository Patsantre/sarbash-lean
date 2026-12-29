import Dogma.JoinedLiquidation
set_option autoImplicit false

namespace Dogma.Joined

theorem counted (n k : Nat) :
    Personal.End.count (fun j => decide (j<k)) n=min n k := by
  induction n with
  | zero => simp [Personal.End.count]
  | succ n ih =>
    simp only [Personal.End.count,ih,decide_eq_true_eq]
    split <;> omega

namespace Events
open Windup.Security

theorem limits (f : Events) (h : f.Admissible) (p : Plan) :
    f.saved p≤f.court.amount ∧ f.saved p≤f.cover p ∧ f.cover p≤f.remainder p ∧
    (0<f.saved p ↔ f.InTime ∧ 0<f.cover p) := by
  have c := (f.security_limit h p).1
  obtain ⟨_,_,_,_,_,_,_,x,_⟩ := h.2.1
  unfold saved
  rw [←timely f p]
  cases f.presented p
  · simp [c]
  · simp [c,Nat.min_le_right,Nat.min_le_left,Nat.lt_min,x]

theorem byUnit (f : Events) (h : f.Admissible) (p : Plan) (j : Nat) :
    protectedUnit {} (f.ledger p) [f.answerTo] f.closing.when f.observed j=true ↔
      j<f.saved p := by
  have a := f.finish h p
  rw [h.2.2.2.2.1] at a
  have e : eligible (f.ledger p) j=true ↔ j<f.remainder p := by
    unfold eligible
    have noCash : (Windup.atClose (f.ledger p).book).credited=0 := Nat.min_zero _
    rw [decide_eq_true_eq,neverCharged _ noCash]
    exact ⟨And.right,fun m => ⟨Nat.zero_le _,m⟩⟩
  have z : (f.ledger p).book=f.closingBook p := rfl
  simp only [protectedUnit,a.2,z,a.1,Option.isSome_some,Bool.true_and]
  change Personal.End.keeps {} (f.guaranty p) f.closing.when [f.answerTo]
    (eligible (f.ledger p)) .liquidation j=true ↔ _
  have lim := (f.security_limit h p).1
  simp only [Personal.End.keeps,Personal.End.matchesUnit,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq,List.any_eq_true,List.mem_cons,List.not_mem_nil,or_false,
    exists_eq_left,e,show (f.guaranty p).cap=f.cover p by rfl,
    show f.answerTo.lo=0 by rfl,show f.answerTo.hi=f.court.amount by rfl]
  have k : Personal.End.addressed (f.guaranty p) f.answerTo=true ∧
      Personal.End.timely {} f.closing.when f.answerTo=true ↔ f.presented p=true := by
    simp [presented]
  simp only [k,saved,false_or,true_and,Nat.zero_le]
  cases f.presented p <;> simp [Nat.lt_min,and_assoc]
  intro m
  exact fun _ => Nat.lt_of_lt_of_le m lim

theorem sameSum (f : Events) (h : f.Admissible) (p : Plan) :
    covered {} (f.ledger p) [f.answerTo] f.closing.when f.observed=f.saved p ∧
    covered {} (f.ledger p) [f.answerTo,f.answerTo] f.closing.when f.observed=f.saved p := by
  have equal : protectedUnit {} (f.ledger p) [f.answerTo] f.closing.when f.observed =
                 fun j => decide (j<f.saved p) := by
    funext j
    rw [Bool.eq_iff_iff,f.byUnit h p,decide_eq_true_eq]
  have c := f.limits h p
  have s : covered {} (f.ledger p) [f.answerTo] f.closing.when f.observed=f.saved p := by
    unfold covered
    rw [equal,counted]
    exact Nat.min_eq_right (Nat.le_trans c.2.1 c.2.2.1)
  exact ⟨s,(preserves {} (f.ledger p) [f.answerTo] f.closing.when f.observed).trans s⟩

theorem late (f : Events) (h : f.Admissible) (p : Plan)
    (after : f.closing.when.through f.court.filed=true) :
    f.saved p=0 := by
  by_cases n : f.saved p=0
  · exact n
  · have ok := ((f.limits h p).2.2.2.mp (Nat.pos_of_ne_zero n)).1
    obtain ⟨_,_,_,_,_,_,_,_,date⟩ := ok
    simp only [Moment.through_iff,Moment.before_iff] at date after
    omega

theorem notPaidTwice (f : Events) (h : f.Admissible) (p : Plan) :
    f.paid+f.actual p+f.remainder p=f.principal.amount ∧
    f.paid+f.actual p+f.saved p≤f.principal.amount ∧
    (f.paid+f.actual p=f.principal.amount → f.saved p=0) := by
  have k : f.paid+f.actual p+f.remainder p=f.principal.amount := (f.noDuplicate p).1
  have a := f.limits h p
  omega

end Events
end Dogma.Joined
