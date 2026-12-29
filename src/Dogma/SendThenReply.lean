import Dogma.SuretyNotice





set_option autoImplicit false

namespace Dogma.SendThenReply
open Personal.NewParty Personal.NewParty.Exact Assumption.Protection Life.Surety

inductive Effect where
  | expression
  | communication
  deriving DecidableEq, Repr

structure Rule where
  start : Clock
  effect : Effect


inductive Delivery where
  | unknown
  | absent
  | reached (recipient : Person) (time : Moment)
  deriving DecidableEq, Repr



structure Mail where
  creditor : Person
  record : Answer → Delivery

def start : Clock → Course → Moment
  | .dispatch => sent
  | .receipt => served

theorem deadline (k x) : last k x.notice = (start k x).day + x.notice.interval := by
  cases k <;> rfl

def coherent (e : Mail) (a : Answer) : Bool :=
  match e.record a with
  | .reached _ t => (whenGiven a).through t
  | _ => true

def Causal (e : Mail) (rs : List Answer) : Prop :=
  ∀ a ∈ rs, ∀ p t, e.record a = .reached p t → (whenGiven a).through t = true

theorem causal_iff (e rs) : rs.all (coherent e) = true ↔ Causal e rs := by
  rw [List.all_eq_true]
  unfold Causal
  apply forall_congr'; intro a
  apply forall_congr'; intro _
  cases h : e.record a <;> simp [coherent,h]



def eligible (k : Clock) (x : Course) (cut : Moment) (a : Answer) :=
  let n := x.notice
  let b := a.body
  b.security == n.security && b.transfer == n.transfer && b.person == n.person && b.explicit &&
    b.circle.any (fun xs => decide (n.incoming ∈ xs)) &&
    (start k x).earlier (whenGiven a) && (whenGiven a).through cut && decide (b.day ≤ last k n)

def Timely (k : Clock) (x : Course) (cut : Moment) (a : Answer) : Prop :=
  let n := x.notice
  let b := a.body
  b.security = n.security ∧ b.transfer = n.transfer ∧ b.person = n.person ∧ b.explicit = true ∧
    (∃ xs, b.circle = some xs ∧ n.incoming ∈ xs) ∧
    (start k x).earlier (whenGiven a) = true ∧ (whenGiven a).through cut = true ∧
    b.day ≤ (start k x).day + n.interval

theorem eligible_iff (k x cut a) : eligible k x cut a = true ↔ Timely k x cut a := by
  cases h : a.body.circle <;> simp [eligible,Timely,h,Option.any,and_assoc,deadline]

def effective (r : Rule) (x : Course) (cut : Moment) (e : Mail) (a : Answer) : Bool :=
  match r.effect, e.record a with
  | .expression, _ => true
  | .communication, .reached p t =>
    p == e.creditor && t.through cut && decide (t.day ≤ last r.start x.notice)
  | _, _ => false

def Effective (r : Rule) (x : Course) (cut : Moment) (e : Mail) (a : Answer) : Prop :=
  r.effect = .expression ∨ ∃ t, e.record a = .reached e.creditor t ∧ t.through cut = true ∧
    t.day ≤ (start r.start x).day + x.notice.interval

theorem effective_iff (r x cut e a) :
    effective r x cut e a = true ↔ Effective r x cut e a := by
  cases h : r.effect <;> cases g : e.record a <;>
    simp [effective,Effective,h,g,deadline,and_assoc]

def accepts (m : Membership) (r : Rule) (x : Course) (cut : Moment)
    (e : Mail) (qs : List Before) (rs : List Answer) :=
  qs.any (earlier m x) || rs.any (fun a => eligible r.start x cut a && effective r x cut e a)

def Approved (m : Membership) (r : Rule) (x : Course) (cut : Moment)
    (e : Mail) (qs : List Before) (rs : List Answer) : Prop :=
  (∃ q ∈ qs, Prior m x q) ∨
  (∃ a ∈ rs, Timely r.start x cut a ∧ Effective r x cut e a)

theorem accepts_iff (m r x cut e qs rs) :
    accepts m r x cut e qs rs = true ↔ Approved m r x cut e qs rs := by
  simp [accepts,Approved,List.any_eq_true,earlier_iff,eligible_iff,effective_iff]

def gap (r : Rule) (x : Course) (cut : Moment) (e : Mail) (rs : List Answer) :=
  r.effect == .communication &&
    rs.any (fun a => eligible r.start x cut a && e.record a == .unknown)

def Missing (r : Rule) (x : Course) (cut : Moment) (e : Mail) (rs : List Answer) : Prop :=
  r.effect = .communication ∧ ∃ a ∈ rs, Timely r.start x cut a ∧ e.record a = .unknown

theorem gap_iff (r x cut e rs) :
    gap r x cut e rs = true ↔ Missing r x cut e rs := by
  simp [gap,Missing,List.any_eq_true,eligible_iff]



def assess (m : Membership) (r : Rule) (x : Course) (cut : Moment)
    (e : Mail) (qs : List Before) (rs : List Answer) : Option Status :=
  if ok x cut && rs.all (coherent e) then
    if accepts m r x cut e qs rs then some .stays
    else if gap r x cut e rs then none
    else if last r.start x.notice < cut.day then some .gone else some .waiting
  else none

def Grounds (m : Membership) (r : Rule) (x : Course) (cut : Moment)
    (e : Mail) (qs : List Before) (rs : List Answer) (s : Status) : Prop :=
  Ordered x cut ∧ Causal e rs ∧
    (let yes := Approved m r x cut e qs rs
     let endDay := (start r.start x).day + x.notice.interval
     match s with
     | .stays => yes
     | .gone => ¬yes ∧ ¬Missing r x cut e rs ∧ endDay < cut.day
     | .waiting => ¬yes ∧ ¬Missing r x cut e rs ∧ cut.day ≤ endDay)

theorem assess_iff (m r x cut e qs rs s) :
    assess m r x cut e qs rs = some s ↔ Grounds m r x cut e qs rs s := by
  cases s <;> simp only [assess,Grounds,←ordered_iff,←causal_iff,←accepts_iff,
    ←gap_iff,←deadline,Bool.and_eq_true]
  all_goals
    split
    · next h =>
      split
      · next a => simp [a,h.1,h.2]
      · next a =>
        split
        · next g => simp [g,a,h.1,h.2]
        · next g =>
          split
          · next l => simp [g,a,h.1,h.2,l,Nat.not_le.mpr l]
          · next l => simp [g,a,h.1,h.2,l,Nat.le_of_not_lt l]
    · next h => exact iff_of_false (by simp) (fun b => h ⟨b.1,b.2.1⟩)

theorem unresolved_iff (m r x cut e qs rs) (h : Ordered x cut) (c : Causal e rs) :
    assess m r x cut e qs rs = none ↔
      ¬Approved m r x cut e qs rs ∧ Missing r x cut e rs := by
  rw [←accepts_iff,←gap_iff]
  simp only [assess,(ordered_iff ..).mpr h,(causal_iff ..).mpr c]
  cases accepts m r x cut e qs rs <;> cases gap r x cut e rs <;> simp
  split <;> decide


theorem future (m r x cut e qs rs a) (h : (whenGiven a).through cut = false)
    (c : coherent e a = true) :
    assess m r x cut e qs (a::rs) = assess m r x cut e qs rs := by
  have u : eligible r.start x cut a = false := by simp [eligible,h]
  simp only [assess,accepts,gap,List.all,List.any,c,u,Bool.false_and,Bool.false_or,
    Bool.true_and]

def deliveredAt (x : Course) (t : Moment) : Course :=
  {x with receivedAt := t.pos, notice := {x.notice with delivered := t.day}}



theorem dispatch_stable (m w x cut e qs rs t) (h : Ordered x cut)
    (g : Ordered (deliveredAt x t) cut) :
    assess m ⟨.dispatch,w⟩ (deliveredAt x t) cut e qs rs =
      assess m ⟨.dispatch,w⟩ x cut e qs rs := by
  unfold assess
  rw [(ordered_iff ..).mpr h,(ordered_iff ..).mpr g]
  rfl


theorem receipt_exact (m x cut e qs rs) (c : Causal e rs) :
    assess m ⟨.receipt,.expression⟩ x cut e qs rs =
      decision m .receipt x cut qs rs := by
  simp only [assess,accepts,gap,effective,(causal_iff ..).mpr c,Bool.and_true]
  rfl



def toCut (cut : Moment) (e : Mail) : Mail :=
  ⟨e.creditor,fun a =>
    match e.record a with
    | .reached p t => if t.through cut then .reached p t else .absent
    | d => d⟩

theorem future_delivery (m r x cut e qs rs) (h : Causal e rs) :
    assess m r x cut (toCut cut e) qs rs = assess m r x cut e qs rs := by
  have c : Causal (toCut cut e) rs := by
    intro a i p t
    cases g : e.record a with
    | reached u b =>
      cases z : b.through cut <;> simp [toCut,g,z]
      rintro rfl rfl
      exact h a i _ _ g
    | _ => simp [toCut,g]
  have ef (a) : effective r x cut (toCut cut e) a = effective r x cut e a := by
    cases g : e.record a with
    | reached u b =>
      cases z : b.through cut <;> cases k : r.effect <;> simp [toCut,effective,g,z,k]
    | _ => cases k : r.effect <;> simp [toCut,effective,g,k]
  have unk (a) : ((toCut cut e).record a == .unknown) = (e.record a == .unknown) := by
    cases g : e.record a with
    | reached u b => cases z : b.through cut <;> simp [toCut,g,z] <;> rfl
    | _ => simp [toCut,g]
  simp only [assess,accepts,gap,ef,unk,(causal_iff ..).mpr h,(causal_iff ..).mpr c]



theorem after_expiry (m r x cut later e qs rs) (h : Ordered x cut)
    (l : cut.through later = true) (past : last r.start x.notice < cut.day) :
    assess m r x later e qs rs = assess m r x cut e qs rs := by
  have p : last r.start x.notice < later.day := by
    rw [Moment.through_iff] at l
    omega
  have j : Ordered x later := by
    refine ⟨?_,h.2⟩
    have z := h.1
    simp only [Moment.through_iff] at z l ⊢
    omega
  have incl (t : Moment) (u : t.day ≤ last r.start x.notice) :
      t.through cut = true ∧ t.through later = true := by
    simp only [Moment.through_iff]
    omega
  have act (a) : eligible r.start x later a = eligible r.start x cut a := by
    by_cases b : a.body.day ≤ last r.start x.notice
    · obtain ⟨s,t⟩ := incl (whenGiven a) b
      simp [eligible,s,t]
    simp [eligible,b]
  have comm (a) : effective r x later e a = effective r x cut e a := by
    cases k : r.effect <;> cases g : e.record a <;> simp [effective,k,g]
    rename_i u b
    by_cases z : b.day ≤ last r.start x.notice
    · obtain ⟨s,t⟩ := incl b z
      simp [s,t]
    simp [z]
  simp only [assess,accepts,gap,act,comm,(ordered_iff ..).mpr h,(ordered_iff ..).mpr j,
    if_pos p,if_pos past]

end Dogma.SendThenReply
