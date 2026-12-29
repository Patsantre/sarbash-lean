import Dogma.AuthorityTime

set_option autoImplicit false
namespace Dogma.Offset.Delegated.Terms
open Foreign (Tender)





def reasons (v : Reading) (d : Pair) (k : Moment) (c : Clock) (s : Size) (t : Tender) :=
  (Foreign.grounds v.parties (scenario d k c s t)).filter
    (usableCause d.passive.term t.due)

def Basis (v : Reading) (d : Pair) (k : Moment) (c : Clock) (s : Size) (t : Tender)
    (b : Foreign.Reason) :=
  Foreign.Cause v.parties (scenario d k c s t) b ∧ (b=.overdue → d.passive.term=.on t.due)

theorem basis_iff (v d k c s t b) :
    b ∈ reasons v d k c s t ↔ Basis v d k c s t b := by
  simp [reasons,Basis,List.mem_filter,Foreign.grounds_iff,reason_iff]

theorem noFiction (v d k c s t) (h : d.passive.term=.missing ∨ d.passive.term=.demand) :
    Foreign.Reason.overdue ∉ reasons v d k c s t := by
  rw [basis_iff]
  rintro ⟨_,p⟩
  rcases h with w|w <;> have z:=p rfl <;> rw [w] at z <;> cases z

def permits (v : Reading) (d : Pair) (k : Moment) (c : Clock) (s : Size) (t : Tender) :=
  let x := scenario d k c s t
  t.frame.principal==d.passive.b && t.frame.proposal.what.giver==d.active.b.creditor &&
  d.active.b.creditor != d.passive.b.debtor && d.active.b.debtor==d.passive.b.creditor &&
  t.frame.proposal.time==d.notice.time && termMatches d.passive.term t.due &&
  (Foreign.inFull t || (s==.part && t.frame.proposal.what.units==amount d)) &&
  documented d x && x.frame.intact && Foreign.usable x && !(reasons v d k c s t).isEmpty

def Power (v : Reading) (d : Pair) (k : Moment) (c : Clock) (s : Size) (t : Tender) :=
  t.frame.principal=d.passive.b ∧ t.frame.proposal.what.giver=d.active.b.creditor ∧
  d.active.b.creditor≠d.passive.b.debtor ∧ d.active.b.debtor=d.passive.b.creditor ∧
  t.frame.proposal.time=d.notice.time ∧
  (d.passive.term=.on t.due ∨ d.passive.term=.missing ∨ d.passive.term=.demand) ∧
  (t.frame.proposal.what.units=t.frame.principal.units ∨
     s=.part ∧ t.frame.proposal.what.units=amount d) ∧
  EventKeys.Unique (paperKeys d (scenario d k c s t)) ∧
  (scenario d k c s t).frame.intact=true ∧
  Foreign.Proper (scenario d k c s t) ∧ ∃ b, Basis v d k c s t b

theorem power_iff (v d k c s t) : permits v d k c s t=true ↔ Power v d k c s t := by
  have existsReason (xs : List Foreign.Reason) : (!xs.isEmpty)=true ↔ ∃ b, b∈xs := by
    cases xs with
    | nil => simp [List.isEmpty]
    | cons x xs => exact iff_of_true rfl ⟨x,List.mem_cons_self ..⟩
  simp only [permits,Power,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    matches_iff,Foreign.inFull,documented_iff,Foreign.usable_iff,existsReason,basis_iff,and_assoc]

theorem dated (v d k c s t) (known : d.passive.term=.on t.due) :
    permits v d k c s t=true ↔ authority v d k c s t=true ∧
      (scenario d k c s t).frame.intact=true := by
  rw [power_iff,authorized_iff]
  simp only [Power,AuthorizedAt,Basis,known,true_or,true_and,implies_true,and_true]
  simp [and_assoc,and_comm,and_left_comm]

theorem ordinarySize (v d k t)
    (ne : d.active.b.creditor≠d.passive.b.debtor)
    (cb : d.active.b.debtor=d.passive.b.creditor) :
    permits v d k .sent .whole t=true ↔ support v.parties d t=true := by
  have agree (j : t.frame.principal=d.passive.b) (m : t.frame.proposal.time=d.notice.time)
      (n : t.frame.proposal.what.units=t.frame.principal.units) :
      scenario d k .sent .whole t=t := by
    simp [scenario,←m,←j,←n]
  rw [power_iff,support_iff]
  simp only [Power,Authorized,Basis,ne,cb,true_and,show Size.whole=Size.part ↔ False from by simp,false_and,or_false]
  apply and_congr_right;intro j
  apply and_congr_right;intro _
  rw [and_iff_right ne]
  apply and_congr_right;intro m
  apply and_congr_right;intro _
  apply and_congr_right;intro n
  rw [agree j m n]
  exact and_congr_right (fun _ => and_left_comm)

def eligible (v : Reading) (d : Pair) (c : Clock) (s : Size) (cut : Moment) :=
  identified d && sameKind d.active d.passive &&
  d.notice.what.received.any fun k => d.notice.time.through k &&
    (operative v d k).through cut && available v d (operative v d k) &&
    d.delegated.any (permits v d k c s)

def AuthorizedUse (v : Reading) (d : Pair) (c : Clock) (s : Size) (cut : Moment) :=
  Identified d ∧ d.active.b.object=d.passive.b.object ∧
  ((∃ k, d.active.b.object=.money k) ∨ (∃ g, d.active.b.object=.thing g) ∧
    d.active.fungible=true ∧ d.passive.fungible=true) ∧
  ∃ k t, d.notice.what.received=some k ∧ d.delegated=some t ∧ d.notice.time.through k=true ∧
    (operative v d k).through cut=true ∧ Clear v d (operative v d k) ∧ Power v d k c s t

theorem eligible_iff (v d c s cut) : eligible v d c s cut=true ↔ AuthorizedUse v d c s cut := by
  cases a : d.notice.what.received <;> cases k : d.delegated <;>
    simp [eligible,AuthorizedUse,a,k,identified_iff,kind_iff,Option.any,available_iff,power_iff,and_assoc]

def applyTo (v d c s cut) :=
  if eligible v d c s cut then close (sheet d).start d.notice.what.amount else none

theorem apply_iff (v d c s cut z) : applyTo v d c s cut=some z ↔
    AuthorizedUse v d c s cut ∧ Consumed (sheet d).start z d.notice.what.amount := by
  rw [← eligible_iff,← consume_iff]
  unfold applyTo
  cases eligible v d c s cut <;> simp

theorem numbers (v d c s cut z) : applyTo v d c s cut=some z ↔
    AuthorizedUse v d c s cut ∧ 0 < amount d ∧
    z=⟨d.passive.b.units-amount d,d.active.b.units-amount d,0,amount d⟩ := by
  rw [apply_iff,← consume_iff]
  simp only [close,sheet,Assets.start,amount]
  split <;> simp_all [eq_comm]
  all_goals omega

end Dogma.Offset.Delegated.Terms
