import Dogma.DepositResolves
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Deposit.Price.Ending

def observed (r : Route) (d : Contribution) (xs : Tape) (t : Moment) :=
  known r t && seen (some d) t == some d && r.original.payment.uid != d.receipt.uid &&
  (part xs t).all (fun e => e.uid != r.original.payment.uid) && sameEnd r xs t &&
    effect (file r d) d t && valid (file r d) d (part xs t)

def Facts (r : Route) (d : Contribution) (xs : Tape) (t : Moment) :=
  known r t=true ∧ seen (some d) t=some d ∧ r.original.payment.uid≠d.receipt.uid ∧
  (∀ e∈part xs t,e.uid≠r.original.payment.uid) ∧ sameEnd r xs t=true ∧
    Effective (file r d) d t ∧ Valid (file r d) d (part xs t)

theorem facts (r d xs t) : observed r d xs t=true ↔ Facts r d xs t := by
  simp [observed,Facts,valid_iff,effect_iff,List.all_eq_true,and_assoc]

def releaseTo (r : Route) (ys : Tape) (e : Step) :=
  match e.what.move with
  | .paid .buyer _ _ => if before ys e.time (fun a => asked a.what.move)
      then some (Phase.out .buyer) else none
  | .paid .seller _ _ =>
    if (r.ends.any (fun v : Moment => v.earlier e.time) || has (prior ys e) .clear) &&
       has (prior ys e) .arrives then some (Phase.out .seller) else none
  | _ => none

def Verified (r : Route) (ys : Tape) (e : Step) :=
  (∃ o n,e.what.move=.paid .seller o n) ∧
  ((∃ v,r.ends=some v ∧ v.earlier e.time=true) ∨
    ∃ a∈ys,a.time.earlier e.time=true ∧ a.what.move=.clear) ∧
  ∃ a∈ys,a.time.earlier e.time=true ∧ a.what.move=.arrives

theorem paidSeller (r ys e) :
    releaseTo r ys e=some (.out .seller) ↔ Verified r ys e := by
  have existsBefore (m : Move) : has (prior ys e) m=true ↔
      ∃ a∈ys,a.time.earlier e.time=true ∧ a.what.move=m := by
    simp [has_iff,prior,List.mem_filter,and_assoc]
  have knownEnd : r.ends.any (fun v : Moment => v.earlier e.time)=true ↔
      ∃ v,r.ends=some v ∧ v.earlier e.time=true := by
    cases r.ends <;> simp [Option.any]
  unfold releaseTo Verified
  cases e.what.move <;> simp [Defects.if_result]
  next k o n =>
    cases k <;> simp only [Defects.if_result,Option.some.injEq,Bool.and_eq_true,
      Bool.or_eq_true,knownEnd,existsBefore] <;> simp

theorem unchanged (r d ys e) : releaseTo r ys e=some (.out .buyer) ↔
    (∃ o n,e.what.move=.paid .buyer o n) ∧ authorizes (file r d) ys e=true := by
  unfold releaseTo authorizes
  cases e.what.move <;> simp [Defects.if_result]
  next k o n => cases k <;> simp [Defects.if_result]

def audit (r : Route) (d : Contribution) (xs : Tape) (t : Moment) :=
  if observed r d xs t then
    match payments (part xs t) with
    | [] => some Phase.held
    | [e] => releaseTo r (part xs t) e
    | _ => none
  else none

theorem issued (r d xs t) : audit r d xs t=some (.out .seller) ↔
    Facts r d xs t ∧ ∃ e,payments (part xs t)=[e] ∧ Verified r (part xs t) e := by
  rw [audit,Defects.if_result,facts]
  cases payments (part xs t) with
  | nil => simp
  | cons e es => cases es <;> simp [paidSeller]

theorem retained (r d xs t) : audit r d xs t=some .held ↔
    hear r (some d) xs t=some (.lodged .held) := by
  have nod (e : Step) : releaseTo r (part xs t) e≠some .held := by
    unfold releaseTo
    cases e.what.move <;> simp [Defects.if_result]
    next k o n => cases k <;> simp [Defects.if_result]
  have pre : audit r d xs t=some .held ↔ Facts r d xs t ∧ payments (part xs t)=[] := by
    rw [audit,Defects.if_result,facts]
    cases payments (part xs t) with
    | nil => simp
    | cons e es => cases es <;> simp [nod]
  rw [pre,depositedAt]
  constructor
  · rintro ⟨⟨k,s,a,b,c,p,q⟩,w⟩
    exact ⟨k,d,s,a,b,c,p,q,w⟩
  rintro ⟨k,y,s,a,b,c,p,q,w⟩
  have u : d=y := by
    unfold seen at s
    cases j : d.accepted && d.receipt.time.through t <;> simp [Option.filter,j] at s
    exact s
  subst y
  exact ⟨⟨k,s,a,b,c,p,q⟩,w⟩

theorem entitlement (r d xs t) :
    can r d xs t .seller=some true ↔ audit r d xs t=some .held ∧ Over r xs t := by
  simp [right,retained]

theorem spent (r d xs t) (h : audit r d xs t=some (.out .seller)) :
    can r d xs t .seller=none := by
  have n : ¬hear r (some d) xs t=some (.lodged .held) := by simp [←retained,h]
  simp [can,n]
end Dogma.Deposit.Price.Ending
