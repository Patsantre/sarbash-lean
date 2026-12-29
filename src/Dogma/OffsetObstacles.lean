import Dogma.OffsetEntry
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Offset.Register.Audit.Detail
open Hearing


inductive Fault where
  | veto | justified
  | deal | fromParty | toParty | activeKey | passiveKey
  | sameParty | debtorIsRecipient | sameClaim | activeAct | passiveAct | empty
  | wrongOpponent | lacksAuthority | unalike | notServed
  | beforeSending | afterCut | activeNotBorn | passiveNotBorn
  | activeNotDue | passiveNotDue | activeBar | passiveBar | activeOld | passiveOld
  deriving Repr, DecidableEq

abbrev Sheet := List (Fault × Bool)

def failed : Sheet → List Fault
  | [] => []
  | (_,true)::xs => failed xs
  | (f,false)::xs => f::failed xs

theorem marks (w : Fault) (xs : Sheet) :
    w ∈ failed xs ↔ (w,false) ∈ xs := by
  induction xs with
  | nil => simp [failed]
  | cons x xs ih => obtain ⟨y,b⟩ := x; cases b <;> simp [failed,ih]

theorem pass (xs : Sheet) :
    failed xs=[] ↔ xs.all Prod.snd=true := by
  induction xs with
  | nil => simp [failed]
  | cons x xs ih => obtain ⟨y,b⟩ := x; cases b <;> simp [failed,List.all,ih]

def names (d : Pair) : Sheet :=
  let n := d.notice.what
  [(.deal,d.notice.deal==d.passive.b.deal),(.fromParty,n.fromParty==d.active.b.creditor),
   (.toParty,n.toParty==d.passive.b.creditor),(.activeKey,n.active==d.active.b.key),
   (.passiveKey,n.passive==d.passive.b.key),(.sameParty,n.fromParty != n.toParty),
   (.debtorIsRecipient,d.passive.b.debtor != n.toParty),(.sameClaim,n.active != n.passive),
   (.passiveAct,d.passive.b.conduct== .doAct),(.activeAct,d.active.b.conduct== .doAct),
   (.empty,decide (0<n.amount))]

def relation (v : Foreign.Reading) (d : Pair) : Sheet :=
  [(.wrongOpponent,d.active.b.debtor==d.passive.b.creditor),
   (.lacksAuthority,d.active.b.creditor==d.passive.b.debtor || d.delegated.any (support v d)),
   (.unalike,sameKind d.active d.passive)]

def timing (v : Offset.Reading) (d : Pair) (k : Moment) : Sheet :=
  [(.activeNotDue,ready d.active k),(.passiveNotDue,ready d.passive k),
   (.activeBar,d.active.bars.isEmpty),(.passiveBar,d.passive.bars.isEmpty),
   (.activeOld,!barred d.active k),(.passiveOld,
     !barred d.passive k || (v.expiry== .author && d.active.b.creditor==d.passive.b.debtor))]

def dates (v : Hearing.Policy) (f : File) (t : Moment) : Sheet :=
  match f.d.notice.what.received with
  | none => [(.notServed,false)]
  | some a =>
    let k := point v f a
    [(.beforeSending,f.d.notice.time.through a),
     (.afterCut,(operative v.view (adjusted v f) a).through t),
     (.activeNotBorn,f.bornActive.through k),(.passiveNotBorn,f.bornPassive.through k)] ++
    timing v.view (adjusted v f) k

def checks (v : Hearing.Policy) (f : File) (t : Moment) : Sheet :=
  [(.veto,!f.prohibited),(.justified,!(v.objection== .justifiedBelief && f.reasonable))] ++
    names f.d ++ relation v.view.parties f.d ++ dates v f t

theorem joined (xs ys : Sheet) :
    (xs++ys).all Prod.snd=(xs.all Prod.snd && ys.all Prod.snd) := by
  induction xs with
  | nil => simp [List.all]
  | cons a xs ih => simp [List.all,ih,Bool.and_assoc]

theorem clear (v f t) :
    failed (checks v f t)=[] ↔ Hearing.Test v f t true := by
  rw [pass,←threshold_iff]
  cases e : f.d.notice.what.received <;>
    simp only [checks,joined,names,relation,dates,timing,e,List.all,threshold,
      identified,address,available,Option.any,Bool.and_true,Bool.true_and,Bool.and_assoc]

theorem possible (v f t) :
    (verdict v f t).allows true=true ↔
    f.availableRight.allows true=true ∧ failed (checks v f t)=[] := by
  rw [clear,Hearing.possible]

theorem verdict_iff (v f t) :
    verdict v f t=if f.availableRight=.conflict then .conflict
      else if failed (checks v f t)=[] then f.availableRight else .no := by
  have eq := (clear v f t).trans (threshold_iff v f t true).symm
  simp only [eq]
  have no : threshold v f t false=false := by simp [threshold]
  cases e : f.availableRight <;> cases h : threshold v f t true <;>
    simp [verdict,e,Evidence.conclude,Evidence.options,Evidence.allows,List.filter,List.any,no,h]
end Dogma.Offset.Register.Audit.Detail
