import Safety
import FollowUp



set_option autoImplicit false
namespace Revision.FilingReview
open Life Life.Ledger Mixed

structure Receipt where
  event : Event
  mark : Model.Recourse
  amount : Money
  deriving Repr, DecidableEq

def readReceipt (p : Model.Rules) (e : Event) : Option Receipt :=
  match marks p e, e.fact with
  | [m], .paid _ _ _ n => some ⟨e,m,n⟩
  | _, _ => none

def receipts (p : Model.Rules) (es : List Event) : List Receipt :=
  es.filterMap (readReceipt p)

def fromSource (j : EventId) (rs : List Receipt) := rs.filter fun r => r.mark.source == j

def totalPaid : List Receipt → Money
  | [] => 0
  | r :: rs => r.amount + totalPaid rs

def earlier (d : Day) (o : Nat) (e : Event) : Bool :=
  e.day < d || (e.day == d && e.order < o)

def preceding (d : Day) (o : Nat) (rs : List Receipt) :=
  rs.filter (fun r => earlier d o r.event)

def payments (i : Input) : List Receipt := receipts i.story.rules (returns i)

def prior (i : Input) (j : EventId) (d : Day) (o : Nat) :=
  preceding d o (fromSource j (payments i))

theorem earlier_iff {d : Day} {o : Nat} {e : Event} :
    earlier d o e = true ↔ e.day < d ∨ e.day = d ∧ e.order < o := by
  simp [earlier]

theorem filter_join {α : Type} (f : α → Bool) (xs ys : List α) :
    (xs ++ ys).filter f = xs.filter f ++ ys.filter f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [List.filter_cons,h,ih]

theorem receipts_join (p : Model.Rules) (xs ys : List Event) :
    receipts p (xs ++ ys) = receipts p xs ++ receipts p ys := by
  unfold receipts
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : readReceipt p x <;> simp [List.filterMap,h,ih]

theorem total_filter_le (rs : List Receipt) (f : Receipt → Bool) :
    totalPaid (rs.filter f) ≤ totalPaid rs := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    cases h : f r <;> simp only [List.filter_cons,h,Bool.false_eq_true,
      ↓reduceIte,totalPaid] <;> simp only [Money] at * <;> omega

variable {p : Model.Rules} {d : Evidence} {a : Model.Answer}
  {i : Input} {z : Answer} {r : Receipt} {es : List Event} {e : Event}
  {x y : Accounts} {j : EventId}

theorem mem_receipts :
    r ∈ receipts p es ↔ r.event ∈ es ∧ marks p r.event = [r.mark] ∧
      ∃ u v w, r.event.fact = .paid u v w r.amount := by
  have one (e : Event) :
      readReceipt p e = some r ↔ r.event = e ∧ marks p r.event = [r.mark] ∧
        ∃ u v w, r.event.fact = .paid u v w r.amount := by
    constructor
    · unfold readReceipt
      split
      · intro eq
        cases Option.some.inj eq
        exact ⟨rfl,by assumption,_,_,_,by assumption⟩
      · simp
    · rintro ⟨rfl,m,u,v,w,f⟩
      simp [readReceipt,m,f]
  unfold receipts
  induction es with
  | nil => simp [List.filterMap]
  | cons x xs ih =>
    have split :
        r ∈ List.filterMap (readReceipt p) (x::xs) ↔
          readReceipt p x = some r ∨ r ∈ List.filterMap (readReceipt p) xs := by
      cases h : readReceipt p x <;> simp [List.filterMap,h,eq_comm]
    simp only [split,one,ih,List.mem_cons,or_and_right]



theorem mem_payments :
    r ∈ payments i ↔
      r.event ∈ i.story.raw.events ∧ r.event.debt = i.story.raw.terms.debt ∧
      r.event.day ≤ i.story.raw.asOf ∧ marks i.story.rules r.event = [r.mark] ∧
      r.mark.payment = r.event.id ∧ r.mark.path.pool = .excess ∧
      ∃ u v w, r.event.fact = .paid u v w r.amount := by
  rw [payments,mem_receipts,returns,List.mem_filter,visible,List.mem_filter]
  constructor
  · rintro ⟨⟨⟨ev,when⟩,extra⟩,m,cash⟩
    simp [separate,m] at extra
    simp at when
    have mem : r.mark ∈ marks i.story.rules r.event := by simp [m]
    exact ⟨ev,when.1,when.2,m,(beq_iff_eq ..).mp (List.mem_filter.mp mem).2,extra,cash⟩
  · rintro ⟨ev,debt,day,m,_,pool,cash⟩
    exact ⟨⟨⟨ev,by simp [debt,day]⟩,by simp [separate,m,pool]⟩,m,cash⟩

theorem mem_prior {day : Day} {o : Nat} :
    r ∈ prior i j day o ↔ r ∈ payments i ∧ r.mark.source = j ∧
      (r.event.day < day ∨ r.event.day = day ∧ r.event.order < o) := by
  simp [prior,preceding,fromSource,List.mem_filter,earlier_iff,and_assoc]

private theorem authorized {w : Payment} (h : authorize a d p e = .ok w) :
    ∃ r, readReceipt p e = some r ∧ r.event = e ∧ w.source = r.mark.source ∧
      w.path = r.mark.path ∧ w.amount = r.amount := by
  simp only [authorize,bind,Except.bind,pure,Except.pure] at h
  split at h
  case h_2 => contradiction
  next m hm =>
    split at h
    case h_2 => contradiction
    next u v who n cash =>
      refine ⟨⟨e,m,n⟩,by simp [readReceipt,hm,cash],rfl,?_⟩
      repeat' first | contradiction | split at h
      cases Except.ok.inj h
      exact ⟨rfl,rfl,rfl⟩


private theorem posted (h : settle a d p x es = .ok y) (mem : r ∈ receipts p es) :
    0 < r.amount ∧ ∃ rem, authorize a d p r.event =
      .ok ⟨r.mark.source,r.mark.path,r.amount,rem⟩ := by
  induction es generalizing x with
  | nil => contradiction
  | cons e es ih =>
    rw [settle] at h
    split at h
    · contradiction
    next w auth =>
      split at h
      · contradiction
      next u post =>
        obtain ⟨s,read,ev,src,path,amt⟩ := authorized auth
        simp only [receipts,List.filterMap,read,List.mem_cons] at mem
        rcases mem with rfl|rest
        · have pos : 0 < w.amount := by
            unfold applyPayment at post
            split at post
            · contradiction
            next v step => exact (post_exact.mp step).1
          rw [← amt,← path,← src,ev]
          exact ⟨pos,w.remaining,auth⟩
        · exact ih h rest

theorem actual (ok : evaluate i = .ok z) (mem : r ∈ payments i) :
    0 < r.amount ∧ ∃ rem, authorize z.principal i.evidence i.story.rules r.event =
      .ok ⟨r.mark.source,r.mark.path,r.amount,rem⟩ :=
  posted (accepted ok).2.2.1 mem



private theorem accounted (h : settle a d p x es = .ok y) (j : EventId) :
    (y j).paid = (x j).paid + totalPaid (fromSource j (receipts p es)) ∧
    (∀ q, (x j).chosen = some q → (y j).chosen = some q) ∧
    ∀ r ∈ fromSource j (receipts p es), (y j).chosen = some r.mark.path := by
  induction es generalizing x with
  | nil =>
    cases Except.ok.inj h
    exact ⟨rfl,fun _ same => same,fun _ mem => by contradiction⟩
  | cons e es ih =>
    rw [settle] at h
    split at h
    · contradiction
    next w auth =>
      split at h
      · contradiction
      next u post =>
        obtain ⟨r,read,_,src,path,amt⟩ := authorized auth
        obtain ⟨sum,lock,all⟩ := ih h
        unfold applyPayment at post
        split at post
        · contradiction
        next v step =>
          cases Except.ok.inj post
          obtain ⟨_,compat,_,rfl⟩ := post_exact.mp step
          have cons : receipts p (e :: es) = r :: receipts p es := by
            simp [receipts,List.filterMap,read]
          rw [cons]
          by_cases eq : r.mark.source = j
          · subst j
            simp only [src,↓reduceIte] at sum lock
            refine ⟨?_,?_,?_⟩
            · simp [fromSource,List.filter_cons,amt,totalPaid,Nat.add_assoc] at sum ⊢
              exact sum
            · intro q chosen
              have eq : w.path = q := by simpa [src,chosen,eq_comm] using compat
              exact lock q (congrArg some eq)
            · simp only [fromSource,List.filter_cons,beq_self_eq_true,↓reduceIte,List.mem_cons]
              rintro t (rfl|mem)
              · exact lock _ (congrArg some path)
              · exact all _ mem
          · have ne : j ≠ w.source := by rw [src];exact Ne.symm eq
            simp only [ne,↓reduceIte] at sum lock
            have diff : (r.mark.source == j) = false := by simpa using eq
            simp only [fromSource,List.filter_cons,diff,Bool.false_eq_true,↓reduceIte]
            exact ⟨sum,lock,all⟩

theorem account (ok : evaluate i = .ok z) (j : EventId) :
    totalPaid (fromSource j (payments i)) = (z.accounts j).paid ∧
    ∀ r ∈ fromSource j (payments i), (z.accounts j).chosen = some r.mark.path := by
  obtain ⟨h,_,paths⟩ := accounted (accepted ok).2.2.1 j
  exact ⟨by simpa [payments] using h.symm,paths⟩

theorem prior_le (ok : evaluate i = .ok z) (j : EventId) (day : Day) (o : Nat) :
    totalPaid (prior i j day o) ≤ z.principal.book.cost j .excess := by
  apply Nat.le_trans (total_filter_le ..)
  rw [(account ok j).1]
  exact no_overpayment ok j

end Revision.FilingReview
