import Dogma.MixedElectionHistory





set_option autoImplicit false
namespace Dogma.MixedElection
open Alternative

inductive Finding where
  | openChoice (p : Power)
  | satisfiedBefore (x : Event) (p : Power)
  | bound (x : Event) (p : Power) (since : Moment) (balance : Option Bond)
  deriving Repr, DecidableEq

def Finding.forOld : Finding → Transfer.Answer
  | .openChoice p => .afterTransfer (.selectOne p.person)
  | .satisfiedBefore .. => .satisfiedBefore
  | .bound _ _ _ none => .afterTransfer .discharged
  | .bound _ _ _ (some b) => .afterTransfer (.claim b)

namespace History
variable (h : History)

def side (x : Event) := if x.time.earlier h.m.date then h.old else h.now
def start (x : Event) := if x.time.earlier h.m.date then h.m.date else x.time
def actor (x : Event) := power h.v (h.side x) x.time
def balance (x : Event) :=
  if h.right.any (h.settles x) then none else some (owes h.now x.what.act)

def finding :=
  match h.pick with
  | none => Finding.openChoice (power h.v h.now h.t)
  | some x =>
    if h.xs.any (satisfies h.old x h.m.date) then .satisfiedBefore x (h.actor x)
    else .bound x (h.actor x) (h.start x) (h.balance x)

def review := if h.gate = .ready then some h.finding else none

def Balance (x : Event) (b : Option Bond) : Prop :=
  (h.PaidAfter x ∧ b = none) ∨ (¬h.PaidAfter x ∧ b = some (owes h.now x.what.act))

def Begins (x : Event) (s : Moment) :=
  (x.time.earlier h.m.date = true ∧ s = h.m.date) ∨
  (h.m.date.earlier x.time = true ∧ s = x.time)

theorem period (x : Event) (c : h.Chosen x) :
    x.time.earlier h.m.date = true ∨ h.m.date.earlier x.time = true := by
  rcases c with g|⟨_,g⟩
  · exact Or.inl (List.mem_filter.mp g.1).2
  · exact Or.inr (List.mem_filter.mp g.1).2

theorem begins_iff (x s) (c : h.Chosen x) : h.start x = s ↔ h.Begins x s := by
  rcases h.period x c with a|a
  · have no : h.m.date.earlier x.time = false := by
      rw [Bool.eq_false_iff,Ne,Moment.before_iff]; rw [Moment.before_iff] at a; omega
    simp [start,Begins,a,no,eq_comm]
  · have no : x.time.earlier h.m.date = false := by
      rw [Bool.eq_false_iff,Ne,Moment.before_iff]; rw [Moment.before_iff] at a; omega
    simp [start,Begins,a,no,eq_comm]

theorem actual (x) (c : h.Chosen x) :
    (h.actor x).person = x.what.actor ∧ x.what.act ∈ h.old.acts ∧
    x.deal = h.old.deal ∧ x.what.debt = h.old.debt := by
  unfold actor power side
  rcases c with p | ⟨_,l⟩
  · have k : x.time.earlier h.m.date = true := (List.mem_filter.mp p.1).2
    rw [if_pos k]
    obtain ⟨d,b,_,_,w,_,i,_⟩ := p.2.1
    exact ⟨w.symm,i,d,b⟩
  · have k : h.m.date.earlier x.time = true := (List.mem_filter.mp l.1).2
    have no : x.time.earlier h.m.date ≠ true := by
      simp only [Ne,Moment.before_iff] at k ⊢; omega
    rw [if_neg no]
    rcases l.2.1 with ⟨d,b,_,_,w,_,i,_⟩|⟨_,w,d,b,_,_,_,_,i,_⟩ <;>
      exact ⟨w.symm,i,d,b⟩

theorem actor_iff (x p) (r : h.Ready) :
    h.actor x = p ↔ Authority h.v (h.side x) x.time p := by
  apply power_iff
  unfold side
  split
  · exact r.1.1
  · exact r.1.2.1

theorem balance_iff (x b) : h.balance x = b ↔ h.Balance x b := by
  unfold balance Balance
  rw [← after_iff]
  cases h.right.any (h.settles x) <;> simp [eq_comm]

theorem review_iff (z : Finding) : h.review = some z ↔ h.Ready ∧ h.finding = z := by
  rw [review,← gate_iff]
  split <;> simp_all

theorem open_iff (p : Power) :
    h.review = some (.openChoice p) ↔
      h.Ready ∧ h.Vacant ∧ Authority h.v h.now h.t p := by
  rw [review_iff]
  refine and_congr_right fun r => ?_
  rw [← power_iff _ _ _ _ r.1.2.1,← vacant_iff,finding]
  cases h.pick with
  | none => simp
  | some x => simp only; cases h.xs.any (satisfies h.old x h.m.date) <;> simp

theorem satisfied_iff (x p) :
    h.review = some (.satisfiedBefore x p) ↔
      h.Ready ∧ h.Prior x ∧ h.PaidBefore x ∧ Authority h.v (h.side x) x.time p := by
  rw [review_iff]
  refine and_congr_right fun r => ?_
  have k : h.Prior x ∧ h.PaidBefore x ↔ h.Chosen x ∧ h.PaidBefore x := by
    refine ⟨fun ⟨u,w⟩ => ⟨Or.inl u,w⟩,?_⟩
    rintro ⟨a | ⟨_,a⟩,b⟩
    · exact ⟨a,b⟩
    · exact False.elim (h.noEarlier x a.1 b)
  rw [← actor_iff _ _ _ r,← and_assoc,k,← picked_iff _ _ (h.ordered r),← before_iff,finding]
  cases h.pick with
  | none => simp
  | some y =>
    by_cases e : y = x
    · subst y; simp only; cases h.xs.any (satisfies h.old x h.m.date) <;> simp
    · simp only; cases h.xs.any (satisfies h.old y h.m.date) <;> simp [e]



theorem bound_iff (x p s b) :
    h.review = some (.bound x p s b) ↔
      h.Ready ∧ h.Chosen x ∧ ¬h.PaidBefore x ∧ Authority h.v (h.side x) x.time p ∧
        h.Begins x s ∧ h.Balance x b := by
  rw [review_iff]
  refine and_congr_right fun r => ?_
  by_cases c : h.Chosen x
  · rw [← actor_iff _ _ _ r,← begins_iff _ _ _ c,← balance_iff,← before_iff,
      finding,(h.picked_iff x (h.ordered r)).mpr c]
    simp only; cases h.xs.any (satisfies h.old x h.m.date) <;> simp [c]
  · have no := mt (h.picked_iff x (h.ordered r)).mp c
    rw [finding]
    cases q : h.pick with
    | none => simp [c]
    | some y =>
      have ne : y ≠ x := fun e => no (by rw [q,e])
      simp only; cases h.xs.any (satisfies h.old y h.m.date) <;> simp [c,ne]

theorem claim_iff (x p s b) :
    h.review = some (.bound x p s (some b)) ↔
    h.Ready ∧ h.Chosen x ∧ ¬h.PaidBefore x ∧ Authority h.v (h.side x) x.time p ∧
      h.Begins x s ∧ ¬h.PaidAfter x ∧ b = owes h.now x.what.act := by
  simp [bound_iff,Balance]

theorem discharged_iff (x p s) :
    h.review = some (.bound x p s none) ↔
    h.Ready ∧ h.Chosen x ∧ ¬h.PaidBefore x ∧ Authority h.v (h.side x) x.time p ∧
      h.Begins x s ∧ h.PaidAfter x := by
  simp [bound_iff,Balance]

theorem stays (x p s b) (out : h.review = some (.bound x p s (some b))) :
    p.person = x.what.actor ∧ x.what.act ∈ h.old.acts ∧
      Cession.Content (owes h.old x.what.act) b ∧ b.debtor = h.old.d ∧
      b.creditor = h.m.next ∧ b.units = x.what.act.units ∧
      b.object = x.what.act.object ∧ b.key = h.m.key ∧ b.deal = h.m.deal := by
  obtain ⟨r,c,_,a,_,_,rfl⟩ := (h.claim_iff ..).mp out
  have u := h.actual x c
  have t := r.1.2.2.2.2.2.1
  rw [← (h.actor_iff x p r).mpr a]
  exact ⟨u.1,u.2.1,((Cession.replace_iff (owes h.old x.what.act) _ .creditor h.m.next).mp rfl).1,
    rfl,rfl,rfl,rfl,t.2.1,t.1⟩



def subject (bs : List Bond) :=
  match h.review with
  | some (.bound _ _ _ (some b)) => bs == [b]
  | _ => false

theorem subject_iff (bs : List Bond) :
    h.subject bs = true ↔ h.Ready ∧ ∃ x, h.Chosen x ∧ ¬h.PaidBefore x ∧
      ¬h.PaidAfter x ∧ bs = [owes h.now x.what.act] := by
  have eq : h.subject bs = true ↔
      ∃ x p s b, h.review = some (.bound x p s (some b)) ∧ bs = [b] := by
    unfold subject
    cases h.review with
    | none => simp
    | some z =>
      cases z with
      | bound x p s b => cases b <;> simp [and_assoc]
      | _ => simp
  rw [eq]
  constructor
  · rintro ⟨x,p,s,b,o,rfl⟩
    obtain ⟨r,c,k,_,_,n,rfl⟩ := (h.claim_iff ..).mp o
    exact ⟨r,x,c,k,n,rfl⟩
  · rintro ⟨r,x,c,k,n,rfl⟩
    exact ⟨x,h.actor x,h.start x,owes h.now x.what.act,
      (h.claim_iff ..).mpr ⟨r,c,k,(h.actor_iff x _ r).mp rfl,
        (h.begins_iff x _ c).mp rfl,n,rfl⟩,rfl⟩

theorem onlyChosen (x) (c : h.Chosen x) (a : Act) :
    h.subject [owes h.now a] = true ↔
    h.Ready ∧ ¬h.PaidBefore x ∧ ¬h.PaidAfter x ∧ a = x.what.act := by
  rw [subject_iff]
  constructor
  · rintro ⟨g,y,d,p,q,e⟩
    have z := h.unique y x (h.ordered g) d c
    subst y
    refine ⟨g,p,q,?_⟩
    cases a; cases b : x.what.act
    all_goals simp [b,owes] at e ⊢; exact e
  · exact fun ⟨g,p,q,e⟩ => ⟨g,x,c,p,q,by rw [e]⟩



theorem laterCut (r : h.Ready) (t : Moment) (le : h.t.through t = true) :
    {h with t := t}.pick = h.pick := by
  let k := {h with t := t}
  have same (x : Event) (i : x ∈ h.right) : k.candidate x = h.candidate x := by
    have past := (r.1.2.2.2.2.2.2.2.1 x (List.mem_filter.mp i).1).2.2.1
    have keep (a) : can h.v a t x = can h.v a h.t x := by
      simp [can,Moment.inside,past,Moment.inclusive past le]
    change (can h.v h.now t x || (h.protectedOld x &&
      x.what.actor == beforeChoice h.v.reading h.now x.time && can h.v h.old t x)) = _
    rw [keep,keep]; rfl
  have rightEq : h.right.find? k.candidate = h.right.find? h.candidate := by
    generalize h.right = xs at same ⊢
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      rw [List.find?_cons,List.find?_cons,same y (by simp),ih (fun z i => same z (by simp [i]))]
  change (match h.left.find? (can h.v h.old h.m.date) with
    | some x => some x | none => h.right.find? k.candidate) = _
  rw [rightEq]; rfl



theorem noSecond (x p s b) (out : h.review = some (.bound x p s b))
    (t : Moment) (le : h.t.through t = true) (ys : List Event)
    (later : ∀ y ∈ ys, h.m.date.earlier y.time = true)
    (r : {h with t := t, xs := h.xs ++ ys}.Ready) :
    let k := {h with t := t, xs := h.xs ++ ys}
    k.review = some (.bound x p s (k.balance x)) := by
  let k := {h with t := t, xs := h.xs ++ ys}
  obtain ⟨g,c,before,a,u,_⟩ := (h.bound_iff ..).mp out
  have eq : {h with t := t}.pick = some x :=
    (h.laterCut g t le).trans ((h.picked_iff x (h.ordered g)).mpr c)
  have same : k.Chosen x :=
    (k.picked_iff x (k.ordered r)).mp ({h with t := t}.persists ys later x eq)
  refine (k.bound_iff ..).mpr ⟨r,same,?_,a,u,(k.balance_iff ..).mp rfl⟩
  rintro ⟨y,i,v⟩
  rcases Joint.append.mp (show y ∈ h.xs ++ ys from i) with m|m
  · exact before ⟨y,m,v⟩
  · have after := later y m
    have first : y.time.through h.m.date = true := v.2.1
    simp only [Moment.before_iff,Moment.through_iff] at after first
    omega

def may (p : Power) (a : Act) :=
  h.review == some (.openChoice p) && choice h.now 1 [a]

theorem may_iff (p a) :
    h.may p a = true ↔ h.Ready ∧ h.Vacant ∧ Authority h.v h.now h.t p ∧ a ∈ h.old.acts := by
  simp only [may,Bool.and_eq_true,beq_iff_eq,open_iff,one]
  exact ⟨fun ⟨⟨g,c,u⟩,_,i⟩ => ⟨g,c,u,i⟩,fun ⟨g,c,u,i⟩ => ⟨⟨g,c,u⟩,g.1.2.1,i⟩⟩

theorem retained (g : h.Ready) (defaultCase : h.old.grantTo = none)
    (timely : h.t.through h.old.deadline = true) (a : Act) :
    h.may ⟨h.old.d,.defaultDebtor⟩ a = true ↔ h.Vacant ∧ a ∈ h.old.acts := by
  rw [may_iff]
  exact ⟨fun u => ⟨u.2.1,u.2.2.2⟩,fun ⟨u,i⟩ => ⟨g,u,⟨Or.inl defaultCase,timely,rfl⟩,i⟩⟩

theorem delay (g : h.Ready) (defaultCase : h.old.grantTo = none)
    (late : h.old.deadline.earlier h.t = true) (a : Act) :
    h.may ⟨h.m.next,.debtorLate⟩ a = true ↔ h.Vacant ∧ a ∈ h.old.acts := by
  rw [may_iff]
  exact ⟨fun u => ⟨u.2.1,u.2.2.2⟩,fun ⟨u,i⟩ => ⟨g,u,⟨Or.inl defaultCase,late,rfl⟩,i⟩⟩

theorem returned (g : h.Ready) (w : Grant) (given : ByGrant h.v h.old w)
    (late : h.old.deadline.earlier h.t = true) (a : Act) :
    h.may ⟨h.old.d,.returned w⟩ a = true ↔ h.Vacant ∧ a ∈ h.old.acts := by
  rw [may_iff]
  exact ⟨fun u => ⟨u.2.1,u.2.2.2⟩,fun ⟨u,i⟩ => ⟨g,u,⟨given,late,rfl⟩,i⟩⟩



def Fits (n : Nat) :=
  (h.Unfixed → ∀ a ∈ h.old.acts, a.units = n) ∧
  ∀ x, h.Prior x → ¬ h.PaidBefore x → x.what.act.units = n

def OrdinaryAddress := ∀ y ∈ h.xs, ¬ h.Former y

theorem oldReady (n : Nat) (r : h.Ready) (d : h.OrdinaryAddress) :
    Transfer.Ready (file h.f n) h.t h.xs := by
  obtain ⟨⟨_,a,_,_,t,_,o,u,_⟩,same,cross,_⟩ := r
  constructor
  · simp only [Transfer.clean,Bool.and_eq_true,List.all_eq_true,bne_iff_ne]
    refine ⟨⟨⟨t,(suitable_iff ..).mpr a⟩,(Trace.ordered_iff ..).mpr o⟩,?_⟩
    exact fun x i => ⟨⟨(u x i).1,(u x i).2.1⟩,(u x i).2.2.1⟩
  constructor
  · rw [Transfer.pending,Bool.eq_false_iff,Ne,List.any_eq_true]
    rintro ⟨x,i,g⟩
    simp only [Bool.and_eq_true,beq_iff_eq] at g
    exact same x i g.1.1 g.1.2 g.2
  · rw [Bool.eq_false_iff,Ne,List.any_eq_true]
    rintro ⟨x,i,g⟩
    rw [h.disputed n x,Bool.or_eq_true,former_iff] at g
    exact g.elim (cross x i) (d x i)

theorem sameAfter (d : h.OrdinaryAddress) :
    h.right.find? h.candidate = h.right.find? (can h.v h.now h.t) ∧
    ∀ x, h.right.any (h.settles x) = h.right.any (satisfies h.now x h.t) := by
  have no (y : Event) (i : y ∈ h.right) : h.protectedOld y = false :=
    Bool.eq_false_iff.mpr fun e => d y (List.mem_filter.mp i).1 ((h.protected_iff y).mp e).1
  generalize h.right = xs at no ⊢
  induction xs with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons y ys ih =>
    obtain ⟨a,b⟩ := ih (fun z i => no z (by simp [i]))
    have k : h.candidate y = can h.v h.now h.t y := by simp [candidate,no y (by simp)]
    have l (x) : h.settles x y = satisfies h.now x h.t y := by simp [settles,no y (by simp)]
    simp [List.find?_cons,k,l,a,b]

private theorem atState (v a t xs) (w : Well a t xs) :
    state v a t xs =
    some (match xs.find? (can v a t) with
      | none => State.free (beforeChoice v.reading a t)
      | some x => State.fixed x) := by
  cases z : xs.find? (can v a t) with
  | none =>
    have no := (Trace.missing ..).mp z
    exact (free_iff ..).mpr ⟨w,fun y i e => no y i ((can_iff ..).mpr e),rfl⟩
  | some x => exact (fixed_iff ..).mpr ⟨w,(first_iff _ _ _ _ _ w.2.2.1).mp z⟩

private theorem afterFree (r : h.Ready) (d : h.OrdinaryAddress) (u : h.Unfixed) :
    (result h.v h.now h.t h.right).map Transfer.Answer.afterTransfer =
      some h.finding.forOld := by
  obtain ⟨f,b⟩ := h.sameAfter d
  rw [result,atState _ _ _ _ (h.well r).2,finding,pick,h.unchosen.mpr u]
  simp only [f]
  cases e : h.right.find? (can h.v h.now h.t) with
  | none => rfl
  | some x =>
    have i := ((first_iff _ _ _ _ _ (h.rightOrder r)).mp e).1
    have k : h.xs.any (satisfies h.old x h.m.date) = false :=
      Bool.eq_false_iff.mpr (mt (h.before_iff x).mp (h.noEarlier x i))
    simp only [k,Bool.false_eq_true,if_false,balance,b]
    cases h.right.any (satisfies h.now x h.t) <;> rfl

private theorem samePrior (n : Nat) (r : h.Ready) (d : h.OrdinaryAddress)
    (x : Event) (u : h.Prior x)
    (fit : ¬ h.PaidBefore x → x.what.act.units = n) :
    Transfer.retained (file h.f n) h.t h.xs x = some h.finding.forOld := by
  have p := (h.picked_iff x (h.ordered r)).mpr (Or.inl u)
  rw [finding,p]
  change (if h.xs.any (satisfies h.old x h.m.date) then some Transfer.Answer.satisfiedBefore
    else if !Transfer.passes (file h.f n) x.what.act then none
    else if h.right.any (satisfies h.now x h.t) then some (.afterTransfer .discharged)
    else some (.afterTransfer (.claim (owes h.now x.what.act)))) = _
  simp only [balance,(h.sameAfter d).2]
  cases k : h.xs.any (satisfies h.old x h.m.date) with
  | true => rfl
  | false =>
    have size := fit (fun g => Bool.false_ne_true (k.symm.trans ((h.before_iff x).mpr g)))
    have fullOk := (full_iff h.f r.1.1).mpr r.1.2.2.2.2.2.1
    have ok : conveys h.f x.what.act = true :=
      (List.all_eq_true ..).mp fullOk _ (h.actual x (Or.inl u)).2.1
    rw [projection _ _ _ size,ok]
    cases h.right.any (satisfies h.now x h.t) <;> rfl




theorem common (n : Nat) (r : h.Ready) (d : h.OrdinaryAddress) :
    (Transfer.review h.v (file h.f n) h.t h.xs = h.review.map Finding.forOld ↔ h.Fits n) ∧
    (Transfer.review h.v (file h.f n) h.t h.xs = none ↔ ¬ h.Fits n) := by
  have z : h.review = some h.finding := (h.review_iff _).mpr ⟨r,rfl⟩
  rw [z]
  simp only [Option.map]
  suffices pair :
      (h.Fits n → Transfer.review h.v (file h.f n) h.t h.xs = some h.finding.forOld) ∧
      (¬ h.Fits n → Transfer.review h.v (file h.f n) h.t h.xs = none) by
    by_cases j : h.Fits n
    · simp [j,pair.1 j]
    · simp [j,pair.2 j]
  have oldOk := h.oldReady n r d
  have w := (h.well r).1
  cases e : h.left.find? (can h.v h.old h.m.date) with
  | none =>
    have u := h.unchosen.mp e
    have st : state h.v h.old h.m.date h.left =
        some (.free (beforeChoice h.v.reading h.old h.m.date)) :=
      (free_iff ..).mpr ⟨w,u,rfl⟩
    have atOld : state h.v (file h.f n).c (file h.f n).move.date
        (Transfer.prior (file h.f n) h.xs) =
        some (.free (beforeChoice h.v.reading h.old h.m.date)) := st
    constructor
    · intro fit
      have all := (full_iff h.f r.1.1).mpr r.1.2.2.2.2.2.1
      have ok : ∀ a ∈ h.old.acts, Transfer.passes (file h.f n) a = true := by
        intro a i
        rw [projection _ _ _ (fit.1 u a i)]
        exact (List.all_eq_true ..).mp all a i
      rw [Transfer.unselected _ _ _ _ _ oldOk atOld ok]
      exact h.afterFree r d u
    · intro fail
      have bad : (file h.f n).c.acts.all (Transfer.passes (file h.f n)) = false := by
        apply Bool.eq_false_iff.mpr
        intro ok
        apply fail
        exact ⟨fun _ a i => ((Transfer.complete ..).mp ((List.all_eq_true ..).mp ok a i)).1,
          fun x p => False.elim (u x p.1 p.2.1)⟩
      simp [Transfer.review,oldOk.1,oldOk.2.1,oldOk.2.2,atOld,bad]
  | some x =>
    have k : h.Prior x := (first_iff _ _ _ _ _ w.2.2.1).mp e
    rw [Transfer.fixed _ _ _ _ x oldOk w k]
    constructor
    · exact fun fit => h.samePrior n r d x k (fit.2 x k)
    · intro fail
      have contra : ¬ (¬h.PaidBefore x → x.what.act.units = n) := by
        intro size
        apply fail
        refine ⟨fun u => False.elim (u x k.1 k.2.1),?_⟩
        intro y p
        have eq : y = x := single _ _ _ _ _ _ p k w.2.2.1
        rwa [eq]
      have no : h.xs.any (satisfies h.old x h.m.date) = false :=
        Bool.eq_false_iff.mpr fun g => contra fun a => False.elim (a ((h.before_iff x).mp g))
      have bad : Transfer.passes (file h.f n) x.what.act = false :=
        Bool.eq_false_iff.mpr fun g => contra fun _ => ((Transfer.complete ..).mp g).1
      have eq : h.xs.any (satisfies (file h.f n).c x (file h.f n).move.date) = false := no
      simp [Transfer.retained,eq,bad]

theorem uniform (n : Nat) (r : h.Ready) (d : h.OrdinaryAddress)
    (u : ∀ a ∈ h.old.acts, a.units = n) :
    Transfer.review h.v (file h.f n) h.t h.xs = h.review.map Finding.forOld :=
  (h.common n r d).1.mpr ⟨fun _ => u,fun x p _ => u _ (h.actual x (Or.inl p)).2.1⟩

end History
end Dogma.MixedElection
