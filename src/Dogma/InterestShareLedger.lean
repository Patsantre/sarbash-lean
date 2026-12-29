import Dogma.CessionPast
import Dogma.CessionApprovalTrials

set_option autoImplicit false

namespace Dogma.Cession.InterestShare
open Mail


inductive Side where
  | kept | sold
  deriving Repr, DecidableEq



structure File where
  original : Right
  box : Box
  earlier : List (Item Action)
  move : Move
  bargain : Bargain
  facts : Votes.Facts
  limits : Ban.Situation
  later : List (Item (Side × Delivery)) := []

def asPay (e : Item (Side × Delivery)) : Item Action :=
  ⟨e.uid,e.deal,e.time,.pay e.what.2⟩

def record (f : File) : List (Item Action) :=
  f.earlier ++ ⟨f.move.id,f.move.deal,f.move.date,.pass f.move (.agreement f.bargain) true⟩ ::
    f.later.map asPay

def paymentOnly (e : Item Action) := match e.what with
  | .pay _ => true
  | _ => false

def cleared (f : File) (r : Right) :=
  Foreign.cashBond r.b && Votes.allowed r f.move f.move.date f.bargain f.facts f.limits

def Eligible (f : File) (r : Right) :=
  r.b.conduct=.doAct ∧ (∃ c, r.b.object=.money c) ∧
  Matches r f.move ∧ 0 < r.b.units ∧ r.char=.ordinary ∧
  Trigger r f.move (.agreement f.bargain) ∧
  Votes.Permitted r f.move f.bargain.quantity f.facts ∧
  (f.limits.ban=false ∨ yes f.move f.move.debtor f.move.date f.facts.approvals=true) ∧
  f.limits.prepaidShort=0

theorem cleared_iff (f r) : cleared f r=true ↔ Eligible f r := by
  have h : f.move.date.through f.move.date=true := by simp [Moment.through]
  simp only [cleared,Bool.and_eq_true,Foreign.cashBond_iff,Votes.approval_iff,
    Eligible,Trigger,h,true_and,and_assoc]



theorem title_iff (f r) (h : Eligible f r) (s : Share) :
    Votes.title r f.move f.move.date f.bargain f.facts .prevent=.shifted s ↔
      Split r f.move f.bargain.quantity s := by
  obtain ⟨_,_,m,u,c,g,p,_⟩ := h
  have pp := p
  obtain ⟨hb,_,⟨v,hv,_⟩,pos,le,part⟩ := pp
  have ok := (Votes.object_iff r f.move f.bargain.quantity f.facts).mpr
    ⟨hb,⟨v,hv⟩,pos,le,part⟩
  have d : f.move.date.through f.move.date=true := by simp [Moment.through]
  have n : count r (.agreement f.bargain)=f.bargain.quantity := Nat.min_eq_right le
  rw [Votes.title_iff]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,z⟩
    rw [← n]
    exact z
  · intro z
    refine ⟨ok,Or.inl p,⟨_,rfl,d,d⟩,d,m,u,c,g,?_,rfl,?_⟩
    · exact n.symm ▸ pos
    · simpa only [n] using z

def openBook (f : File) : Option Share := do
  if !(Trace.ordered (record f) && f.earlier.all paymentOnly) then none else
  let a ← review f.original f.box f.move.date f.earlier
  if cleared f a.current then some (splitAt a.current f.move f.bargain.quantity) else none

def Opened (f : File) (s : Share) :=
  Trace.Admissible (record f) ∧ (∀ e ∈ f.earlier, paymentOnly e=true) ∧
  ∃ a, review f.original f.box f.move.date f.earlier=some a ∧ Eligible f a.current ∧
    Votes.title a.current f.move f.move.date f.bargain f.facts .prevent=.shifted s

theorem guard_some {α : Type} (b : Bool) (x : Option α) (y : α) :
    (if b then x else none)=some y ↔ b=true ∧ x=some y := by cases b <;> simp

theorem openBook_iff (f s) : openBook f=some s ↔ Opened f s := by
  simp only [openBook,Bool.not_eq_true',Bool.eq_false_iff,ite_not,guard_some,
    Option.bind_eq_bind,Option.bind_eq_some,Bool.and_eq_true,Trace.ordered_iff,
    List.all_eq_true,cleared_iff,Option.some.injEq,split_iff,Opened,and_assoc]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply exists_congr; intro a
  apply and_congr_right; intro _
  apply and_congr_right; intro h
  exact (title_iff f a.current h s).symm

theorem opening (f s) (h : openBook f=some s) :
    s.prior.b.creditor=f.move.old ∧ s.acquired.b.creditor=f.move.next ∧
    f.move.old≠f.move.next ∧ s.acquired.b.units=f.bargain.quantity ∧ 0<s.acquired.b.units ∧
    s.prior.terms=s.acquired.terms ∧
    ∃ a, review f.original f.box f.move.date f.earlier=some a ∧
      s.prior.b.units+s.acquired.b.units=a.current.b.units ∧
      a.current.b.units+a.toHolder+a.toOthers=f.original.b.units := by
  obtain ⟨_,_,a,r,e,t⟩ := (openBook_iff ..).mp h
  have sp := (title_iff _ _ e _).mp t
  obtain ⟨_,_,⟨_,_,_,old,ne,_⟩,_,_,_,⟨_,_,_,pos,le,_⟩,_⟩ := e
  obtain rfl := (split_iff ..).mpr sp
  exact ⟨old,rfl,ne,rfl,pos,rfl,a,r,Nat.sub_add_cancel le,(no_duplicate _ _ _ _ _ r).1⟩

def payments (f : File) (t : Moment) (i : Side) :=
  (f.later.filter fun e => e.what.1 == i && e.time.through t).map asPay

theorem once (f t i e) : e ∈ payments f t i ↔
    ∃ x ∈ f.later, x.what.1=i ∧ x.time.through t=true ∧ asPay x=e := by
  simp [payments,List.mem_map,List.mem_filter,and_assoc]

theorem disjoint (f t u a b) (ha : a ∈ payments f t .kept)
    (hb : b ∈ payments f u .sold) (h : Trace.Admissible (record f)) :
    a.uid ≠ b.uid := by
  obtain ⟨x,hx,k,_,rfl⟩ := (once ..).mp ha
  obtain ⟨y,hy,l,_,rfl⟩ := (once ..).mp hb

  have mapped : Trace.Admissible (f.later.map asPay) := by
    unfold record at h
    generalize f.earlier = es at h
    induction es with
    | nil => cases h; assumption
    | cons _ _ ih => cases h; apply ih; assumption
  generalize f.later = es at hx hy mapped
  induction es with
  | nil => cases hx
  | cons z zs ih =>
    cases mapped with
    | cons _ _ rest sep =>
      rcases List.mem_cons.mp hx with rfl|hx1 <;> rcases List.mem_cons.mp hy with rfl|hy1
      · rw [k] at l; contradiction
      · exact (sep _ (List.mem_map.mpr ⟨_,hy1,rfl⟩)).1
      · exact Ne.symm (sep _ (List.mem_map.mpr ⟨_,hx1,rfl⟩)).1
      · exact ih hx1 hy1 rest

def initial (f : File) (s : Share) : Side → State
  | .kept => beginAt s.prior
  | .sold => ⟨f.move.old,s.acquired,[f.move],0,0,0⟩



structure Base where
  kept : Nat
  sold : Nat
  intervening : Nat
  paid : Nat
  deriving Repr, DecidableEq

def Base.total (a : Base) := a.kept + a.sold + a.intervening

def point (f : File) (s : Share) (t : Moment) : Option Base := do
  let a ← review f.original f.box t f.earlier
  let k ← run f.box (initial f s .kept) (payments f t .kept)
  let n ← run f.box (initial f s .sold) (payments f t .sold)
  let left := s.prior.b.units+s.acquired.b.units
  if left ≤ a.current.b.units then
    some ⟨k.current.b.units,n.current.b.units,a.current.b.units-left,
      a.toHolder+a.toOthers+k.toHolder+k.toOthers+n.toHolder+n.toOthers⟩
  else none

def At (f : File) (s : Share) (t : Moment) (v : Base) :=
  ∃ a k n, review f.original f.box t f.earlier=some a ∧
    History f.box (initial f s .kept) (payments f t .kept) k ∧
    History f.box (initial f s .sold) (payments f t .sold) n ∧
    v.kept=k.current.b.units ∧ v.sold=n.current.b.units ∧
    v.intervening+s.prior.b.units+s.acquired.b.units=a.current.b.units ∧
    v.paid=a.toHolder+a.toOthers+k.toHolder+k.toOthers+n.toHolder+n.toOthers

theorem point_iff (f s t v) : point f s t=some v ↔ At f s t v := by
  simp only [point,Option.bind_eq_bind,Option.bind_eq_some,run_iff,At]
  constructor
  · rintro ⟨a,h,k,hk,n,hn,r⟩
    split at r
    · cases r
      exact ⟨a,k,n,h,hk,hn,rfl,rfl,by simp only; omega,rfl⟩
    · contradiction
  · obtain ⟨i,j,l,m⟩ := v
    rintro ⟨a,k,n,h,hk,hn,rfl,rfl,w,rfl⟩
    refine ⟨a,h,k,hk,n,hn,?_⟩
    simp only at w
    rw [if_pos (by omega)]
    simp only [Option.some.injEq,Base.mk.injEq,true_and,and_true]
    omega

theorem conserve (f s t v) (h : At f s t v) : v.total+v.paid=f.original.b.units := by
  obtain ⟨a,k,n,r,hk,hn,i,j,l,m⟩ := h
  have eq := (no_duplicate _ _ _ _ _ r).1
  have u := (Mail.balance _ _ _ _ hk).1
  have w := (Mail.balance _ _ _ _ hn).1
  simp only [assigned,initial,beginAt,Nat.add_zero] at u w
  unfold Base.total
  omega

theorem paymentsBound (f s t v) (h : At f s t v) :
    v.kept≤s.prior.b.units ∧ v.sold≤s.acquired.b.units := by
  obtain ⟨a,k,n,_,hk,hn,i,j,_⟩ := h
  have u := (Mail.balance _ _ _ _ hk).1
  have w := (Mail.balance _ _ _ _ hn).1
  simp only [assigned,initial,beginAt,Nat.add_zero] at u w
  omega

theorem priorCut (f s t) (h : openBook f=some s)
    (after : f.move.date.through t=true) :
    (f.earlier.filter fun e => e.time.through t) =
      (f.earlier.filter fun e => e.time.through f.move.date) := by
  have sep : ∀ e ∈ f.earlier, e.time.earlier f.move.date=true := by
    have hist := ((openBook_iff ..).mp h).1
    unfold record at hist
    generalize f.earlier=es at hist ⊢
    induction es with
    | nil => simp
    | cons x xs ih =>
      cases hist with
      | cons _ _ tail ord =>
        intro e he
        rcases List.mem_cons.mp he with rfl|j
        · exact (Moment.before_iff ..).mpr (ord _ (Joint.append.mpr (Or.inr (.head _)))).2
        exact ih tail e j
  have same : (f.earlier.filter fun e => e.time.through t) =
      (f.earlier.filter fun e => e.time.through f.move.date) := by
    generalize f.earlier=es at sep ⊢
    induction es with
    | nil => rfl
    | cons x xs ih =>
      have p := sep x (.head _)
      have g : x.time.through f.move.date=true ∧ x.time.through t=true := by
        simp only [Moment.before_iff,Moment.through_iff] at p after ⊢
        omega
      simp only [List.filter,g.1,g.2,if_true,ih (fun e k => sep e (.tail _ k))]
  exact same

theorem afterMove (f s t v) (h : openBook f=some s) (atTime : At f s t v)
    (after : f.move.date.through t=true) : v.intervening=0 := by
  obtain ⟨_,_,_,_,_,_,a,ha,eq,_⟩ := opening f s h
  obtain ⟨b,_,_,hb,_,_,_,_,w,_⟩ := atTime
  have same := priorCut f s t h after
  unfold review at ha hb
  rw [same,ha] at hb
  cases hb
  omega

theorem subsequent (f s) (h : openBook f=some s) :
    ∀ x ∈ f.later, f.move.date.earlier x.time=true := by
  have hist := ((openBook_iff ..).mp h).1
  unfold record at hist
  have sep : ∀ x ∈ f.later, f.move.date.earlier x.time=true := by
    generalize f.earlier=es at hist
    induction es with
    | nil =>
      cases hist with
      | cons _ _ _ ord =>
        exact fun x j => (Moment.before_iff ..).mpr (ord _ (List.mem_map.mpr ⟨x,j,rfl⟩)).2
    | cons x xs ih => cases hist; apply ih; assumption
  exact sep

theorem beforeMove (f s t v) (h : openBook f=some s) (atTime : At f s t v)
    (early : t.through f.move.date=true) :
    v.kept=s.prior.b.units ∧ v.sold=s.acquired.b.units := by
  have noneHere (i) : payments f t i=[] := by
    unfold payments
    rw [show (f.later.filter fun e => e.what.1 == i && e.time.through t)=[] from by
      rw [List.filter_eq_nil]
      intro x j k
      have l := subsequent f s h x j
      simp only [Bool.and_eq_true,Moment.before_iff,Moment.through_iff] at k l early
      omega]
    rfl
  obtain ⟨_,k,n,_,hk,hn,i,j,_⟩ := atTime
  rw [noneHere] at hk hn
  cases hk; cases hn
  exact ⟨i,j⟩


section Full


def Single (f : File) := ∀ x ∈ f.later, x.what.1=Side.sold

def passItem (f : File) : Item Action :=
  ⟨f.move.id,f.move.deal,f.move.date,.pass f.move (.agreement f.bargain) true⟩

theorem cutRecord (f s t) (h : openBook f=some s) (one : Single f) :
    ((record f).filter fun x => x.time.through t) =
    (f.earlier.filter fun x => x.time.through t) ++
      (if f.move.date.through t then passItem f :: payments f t .sold else []) := by
  have late := subsequent f s h
  have eq : ((f.later.map asPay).filter fun x => x.time.through t)=payments f t .sold := by
    unfold payments Single at *
    generalize f.later=xs at one ⊢
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      specialize ih (fun y j => one y (.tail _ j))
      have x' := one x (.head _)
      cases d : x.time.through t <;> simp [List.filter,asPay,x',d] at ih ⊢ <;> exact ih
  have cut (xs ys : List (Item Action)) (p : Item Action → Bool) :
      (xs++ys).filter p = xs.filter p ++ ys.filter p := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases a : p x <;> simp [List.filter,a] at ih ⊢ <;> exact ih
  rw [record,cut,List.filter,eq]
  cases d : f.move.date.through t
  · have nil : payments f t .sold=[] := by
      unfold payments
      suffices (f.later.filter fun e => e.what.1==Side.sold && e.time.through t)=[] by rw [this];rfl
      rw [List.filter_eq_nil]
      intro x j
      have l := late x j
      rw [←Bool.not_eq_true,Moment.through_iff] at d
      simp only [Bool.and_eq_true,Moment.before_iff,Moment.through_iff] at l ⊢
      omega
    simp [nil,d]
  · simp [d,passItem]

theorem replayAppend (b : Box) (u : State) (xs ys) :
    run b u (xs++ys)=(run b u xs).bind (fun a => run b a ys) := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,run,ih]
    cases Mail.next b u x with
    | none => rfl
    | some z => exact ih z



def Same (u z : State) :=
  u.current=z.current ∧ u.first=z.first ∧ u.history=z.history

theorem reproduce (b a xs z) (hist : History b a xs z)
    (only : ∀ e ∈ xs, paymentOnly e=true) (p : State) (start : Same a p) :
    ∃ u, run b p xs=some u ∧ Same z u := by
  induction hist generalizing p with
  | empty => exact ⟨_,rfl,start⟩
  | add s v z x es step _ ih =>
    obtain ⟨dc,df,dh⟩ := start
    have head := only x (.head _)
    cases e : x.what with
    | pass => simp [paymentOnly,e] at head
    | pay d =>
      have equal : uncertain b s x.time d.recipient=uncertain b p x.time d.recipient := by
        simp only [uncertain,dc,df,dh]
      simp only [Mail.next,e,dc,equal] at step
      split at step
      · contradiction
      next good =>
        split at step
        · contradiction
        next sure =>
          cases step
          let a := consume b p ⟨x.uid,x.deal,x.time,d⟩
          obtain ⟨u,r,g⟩ := ih (fun y j => only y (.tail _ j)) a (by
            simp [a,Same,consume,discharge,addressee,participant,dc,df,dh])
          exact ⟨u,by simp [run,Mail.next,e,good,sure]; exact r,g⟩

theorem noTransfers (b a xs z) (hist : History b a xs z)
    (only : ∀ e ∈ xs, paymentOnly e=true) :
    z.first=a.first ∧ z.history=a.history := by
  induction hist with
  | empty => exact ⟨rfl,rfl⟩
  | add s v z x es step _ ih =>
    have head := only x (.head _)
    specialize ih (fun y j => only y (.tail _ j))
    cases e : x.what with
    | pass => simp [paymentOnly,e] at head
    | pay =>
      simp only [Mail.next,e] at step
      split at step
      · contradiction
      split at step
      · contradiction
      cases step; exact ih

theorem onlyLater (f t i) : ∀ e ∈ payments f t i, paymentOnly e=true := by
  intro e m
  obtain ⟨_,_,_,_,rfl⟩ := (once ..).mp m
  rfl

end Full
end Dogma.Cession.InterestShare
