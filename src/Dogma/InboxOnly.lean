import Dogma.InboxReport




set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Only
open Life Life.Ledger Mixed Revision Integrated Common
open ReturnToDebtor (claim arose)
abbrev Item := ReturnToDebtor.View

inductive Rule where
  | object
  | exclusive
  deriving DecidableEq, Repr

inductive What where
  | restitution
  | substituteRecourse
  | substituteLosses
  | independent
  deriving DecidableEq, Repr

structure Part where
  origin : EventId
  fromDebtor : Person
  against : Person
  what : What
  amount : Nat
  deriving DecidableEq, Repr

inductive Finding where
  | separate
  | noSource
  | ambiguous
  | wrongParties
  | unresolved (atOrigin : Outcome)
  | outside
  | excluded
  | noAmount
  | satisfied
  | over (balance : Nat)
  | includePart (remaining : Nat)
  deriving DecidableEq, Repr

def rows (t : Result) (id : EventId) :=
  t.items.filter fun x => x.event.source==id

def atRow (v : Rule) (p : Part) (x : Item) : Finding :=
  if p.what=.independent then .separate
  else if p.fromDebtor≠x.debtor ∨ p.against≠x.creditor then .wrongParties
  else match x.event.decision with
  | .due _ _ _ r =>
    if p.what≠.restitution then
      if v=.exclusive then .excluded else .outside
    else if p.amount=0 then .noAmount
    else if r=0 then .satisfied
    else if p.amount≤r then .includePart (r-p.amount) else .over r
  | y => .unresolved y

def ask (v : Rule) (t : Result) (p : Part) : Finding :=
  if p.what=.independent then .separate
  else match rows t p.origin with
    | [] => .noSource
    | [x] => atRow v p x
    | _ => .ambiguous



def Unique (t : Result) (id : EventId) (x : Item) :=
  ∃ a b, t.items=a++x::b ∧ x.event.source=id ∧
    (∀ y ∈ a, y.event.source≠id) ∧ (∀ y ∈ b, y.event.source≠id)

theorem none_iff (xs : List Item) (id : EventId) :
    xs.filter (fun x => x.event.source==id)=[] ↔ ∀ y ∈ xs, y.event.source≠id := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    by_cases e : y.event.source=id
    · simp [List.filter,e]
    · have d : (y.event.source==id)=false := Bool.eq_false_iff.mpr (fun a => e ((beq_iff_eq ..).mp a))
      simp [List.filter,d,ih,or_imp,forall_and,e]

theorem only_iff (t : Result) (id : EventId) (x : Item) :
    rows t id=[x] ↔ Unique t id x := by
  unfold rows Unique
  generalize t.items=xs
  constructor
  · induction xs with
    | nil => simp
    | cons y ys ih =>
      by_cases e : y.event.source=id
      · intro h
        simp only [List.filter,e,beq_self_eq_true,if_true,List.cons.injEq] at h
        obtain ⟨rfl,m⟩ := h
        exact ⟨[],ys,rfl,e,by simp,(none_iff ..).mp m⟩
      · intro h
        have d : (y.event.source==id)=false := Bool.eq_false_iff.mpr (fun a => e ((beq_iff_eq ..).mp a))
        simp only [List.filter,d,Bool.false_eq_true,if_false] at h
        obtain ⟨a,b,eq,r,u,k⟩ := ih h
        refine ⟨y::a,b,by rw [eq];rfl,r,?_,k⟩
        intro v w
        rcases List.mem_cons.mp w with rfl|m
        · exact e
        · exact u _ m
  · rintro ⟨a,b,rfl,h,p,q⟩
    induction a with
    | nil => simp [List.filter,h,(none_iff ..).mpr q]
    | cons y ys ih =>
      have d : (y.event.source==id)=false :=
        Bool.eq_false_iff.mpr (fun a => p _ (.head _) ((beq_iff_eq ..).mp a))
      have g := ih (fun a m => p _ (.tail _ m))
      simp only [List.cons_append,List.filter,d]
      exact g

theorem member {t id x} (h : Unique t id x) : x ∈ t.items ∧ x.event.source=id := by
  have m : x ∈ rows t id := by rw [(only_iff ..).mpr h];exact List.mem_cons_self ..
  have k := List.mem_filter.mp m
  exact ⟨k.1,(beq_iff_eq ..).mp k.2⟩

theorem independent (v t) (p : Part) (h : p.what=.independent) :
    ask v t p=.separate := by simp [ask,h]

theorem rival (t) (p : Part) (x d c n r)
    (u : Unique t p.origin x) (e : p.what=.substituteRecourse)
    (a : p.fromDebtor=x.debtor) (b : p.against=x.creditor)
    (h : x.event.decision=.due d c n r) :
    ask .object t p=.outside ∧ ask .exclusive t p=.excluded := by
  simp [ask,(only_iff ..).mpr u,atRow,e,a,b,h]

theorem losses (t) (p : Part) (x d c n r)
    (u : Unique t p.origin x) (e : p.what=.substituteLosses)
    (a : p.fromDebtor=x.debtor) (b : p.against=x.creditor)
    (h : x.event.decision=.due d c n r) :
    ask .object t p=.outside ∧ ask .exclusive t p=.excluded := by
  simp [ask,(only_iff ..).mpr u,atRow,e,a,b,h]

theorem permit (v t p r) :
    ask v t p=.includePart r ↔
    ∃ x d c n u, Unique t p.origin x ∧ p.what=.restitution ∧
      p.fromDebtor=x.debtor ∧ p.against=x.creditor ∧
      x.event.decision=.due d c n u ∧ 0<p.amount ∧ p.amount+r=u := by
  constructor
  · unfold ask
    split
    · intro e; contradiction
    · next g =>
      split
      · intro e; contradiction
      · next x eq =>
        intro h
        unfold atRow at h
        rw [if_neg g] at h
        split at h
        · contradiction
        · next s =>
          simp at s
          split at h
          · next d c n u f =>
            split at h
            · split at h <;> contradiction
            · next other =>
              have k : p.what=.restitution := by
                by_cases e : p.what=.restitution
                · exact e
                · exact False.elim (other e)
              split at h
              · contradiction
              · split at h
                · contradiction
                · split at h
                  · exact ⟨x,d,c,n,u,(only_iff ..).mp eq,k,s.1,s.2,f,by omega,by
                      have a := Finding.includePart.inj h; omega⟩
                  · contradiction
          · contradiction
      · intro e; contradiction
  · rintro ⟨x,d,c,n,u,k,e,a,b,j,l,m⟩
    have t0 : p.amount≠0 := by omega
    have a0 : u≠0 := by omega
    have r0 : p.amount≤u := by omega
    have f : u-p.amount=r := by omega
    simp [ask,(only_iff ..).mpr k,e,atRow,a,b,j,t0,a0,r0,f]

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Only
