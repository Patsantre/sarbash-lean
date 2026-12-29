import Dogma.MilestoneLegacy
set_option autoImplicit false

namespace Dogma.Mercy.WaiverPaths
open Milestones



inductive Link where | either | together
  deriving Repr, DecidableEq

structure File extends Book where
  proposedLink : Link
  acceptedLink : Link
  deriving Repr, DecidableEq

abbrev Rows := List (Item Action)


def ordered : Rows → Bool
  | [] => true
  | x::xs => xs.all (fun y => x.uid != y.uid && x.time.through y.time) && ordered xs

def Chronological : Rows → Prop
  | [] => True
  | x::xs => (∀ y ∈ xs, x.uid ≠ y.uid ∧ x.time.through y.time=true) ∧ Chronological xs

theorem ordered_iff (xs) : ordered xs=true ↔ Chronological xs := by
  induction xs with
  | nil => simp [ordered,Chronological]
  | cons x xs ih => simp [ordered,Chronological,List.all_eq_true,ih]

def header (f : File) : Book := {f.toBook with events:=[]}

def check (f : File) (c : Moment) :=
  let r := f.proposed
  let es := posted f.toBook c
  valid (header f) c && decide (0<r.threshold ∧ r.extra.length=1 ∧
    0<r.agreement.remission ∧ r.agreement.remission<r.original.units) &&
    (match r.original.object with | .money _ => true | _ => false) &&
    r.original.conduct==.doAct && ordered es &&
    es.all fun e => e.uid != r.agreement.id && r.agreement.signed.earlier e.time && line r e

def Usable (f : File) (c : Moment) :=
  let r := f.proposed
  Valid (header f) c ∧
  (0<r.threshold ∧ r.extra.length=1 ∧ 0<r.agreement.remission ∧
    r.agreement.remission<r.original.units) ∧
  (∃ u, r.original.object=.money u) ∧ r.original.conduct=.doAct ∧
  Chronological (posted f.toBook c) ∧
  ∀ e ∈ f.events, e.time.through c=true →
    e.uid≠r.agreement.id ∧ r.agreement.signed.earlier e.time=true ∧ Fact r e

theorem check_iff (f c) : check f c=true ↔ Usable f c := by
  have currency (o : Object) :
      (match o with | .money _ => true | _ => false)=true ↔ ∃ u, o=.money u := by
    cases o <;> simp
  simp only [check,Usable,Bool.and_eq_true,valid_iff,decide_eq_true_eq,currency,beq_iff_eq,
    ordered_iff,List.all_eq_true,posted_iff,bne_iff_ne,line_iff,and_assoc,and_imp]

def signed (f : File) (c : Moment) :=
  decide (f.proposedLink=f.acceptedLink ∧ f.proposed=f.accepted) &&
    agrees .contract f.proposed.agreement f.proposed.original c f.rights

def Agreed (f : File) (c : Moment) :=
  f.proposedLink=f.acceptedLink ∧ Signed f.toBook c

theorem signed_iff (f c) : signed f c=true ↔ Agreed f c := by
  simp [signed,Agreed,Signed,agreement,and_assoc]

def paid (f : File) (t : Moment) := volume f.proposed.original t (money f.events)

def Paid (f : File) (t : Moment) :=
  ∃ n, Received f.proposed.original t (money f.events) n ∧ f.proposed.threshold≤n

def Act (f : File) (t : Moment) :=
  ∀ a ∈ f.proposed.extra, ∃ e ∈ f.events, e.time.through t=true ∧ e.what=.event a .yes

def grounds (f : File) (t : Moment) :=
  (decide (f.proposed.threshold ≤ paid f t),
   f.proposed.extra.all fun a => f.events.any fun e =>
     e.time.through t && decide (e.what=.event a .yes))

theorem grounds_iff (f t) :
    ((grounds f t).1=true ↔ Paid f t) ∧ ((grounds f t).2=true ↔ Act f t) := by
  simp [grounds,Paid,Act,paid,← received_iff,List.all_eq_true,List.any_eq_true,and_assoc]

def test (f : File) (t : Moment) :=
  let p := grounds f t
  t.through f.proposed.deadline &&
    match f.proposedLink with
    | .either => p.1 || p.2
    | .together => p.1 && p.2

def Enough (f : File) (t : Moment) :=
  t.through f.proposed.deadline=true ∧
    match f.proposedLink with
    | .either => Paid f t ∨ Act f t
    | .together => Paid f t ∧ Act f t

theorem test_iff (f t) : test f t=true ↔ Enough f t := by
  cases h : f.proposedLink <;>
    simp [test,Enough,h,(grounds_iff f t).1,(grounds_iff f t).2]


theorem trans {a b c : Moment} (h : a.through b=true) (g : b.through c=true) :
    a.through c=true := by
  simp only [Moment.through_iff] at *
  omega

theorem antisym {a b : Moment} (h : a.through b=true) (g : b.through a=true) :
    a=b := by
  cases a; cases b
  simp only [Moment.through_iff,Moment.mk.injEq] at *
  omega


theorem earliest_iff (p : Moment → Bool) (xs : Rows) (t : Moment) (h : Chronological xs) :
    (xs.find? fun x => p x.time).map Item.time=some t ↔
      (∃ x ∈ xs, x.time=t) ∧ p t=true ∧
      ∀ y ∈ xs, p y.time=true → t.through y.time=true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [Chronological] at h
    rw [List.find?_cons]
    cases u : p x.time with
    | false =>
      change (xs.find? fun y => p y.time).map Item.time=some t ↔ _
      rw [ih h.2]
      constructor
      · rintro ⟨⟨e,m,rfl⟩,v,l⟩
        refine ⟨⟨e,.tail _ m,rfl⟩,v,?_⟩
        intro y my w
        rcases List.mem_cons.mp my with rfl|k
        · simp [u] at w
        exact l y k w
      · rintro ⟨⟨e,m,rfl⟩,v,l⟩
        rcases List.mem_cons.mp m with rfl|k
        · simp [u] at v
        exact ⟨⟨e,k,rfl⟩,v,fun y my => l y (.tail _ my)⟩
    | true =>
      change some x.time=some t ↔ _
      rw [Option.some.injEq]
      constructor
      · rintro rfl
        refine ⟨⟨x,.head _,rfl⟩,u,?_⟩
        intro y m _
        rcases List.mem_cons.mp m with rfl|k
        · simp [Moment.through]
        exact (h.1 _ k).2
      · rintro ⟨⟨e,m,rfl⟩,_,l⟩
        rcases List.mem_cons.mp m with rfl|k
        · rfl
        exact antisym (h.1 e k).2 (l x (.head _) u)

def trigger (f : File) (c : Moment) :=
  if signed f c then
    ((posted f.toBook c).find? fun e => test f e.time).map Item.time
  else none

def FirstAt (f : File) (c t : Moment) :=
  Agreed f c ∧ (∃ e ∈ f.events, e.time=t) ∧ t.through c=true ∧ Enough f t ∧
    ∀ y ∈ f.events, y.time.through c=true → Enough f y.time → t.through y.time=true

theorem first_iff (f c t) (v : Usable f c) :
    trigger f c=some t ↔ FirstAt f c t := by
  unfold trigger FirstAt
  rw [←signed_iff]
  split
  · rename_i h
    rw [and_iff_right h,earliest_iff _ _ _ v.2.2.2.2.1]
    simp only [posted_iff,test_iff,and_imp]
    constructor
    · rintro ⟨⟨e,⟨m,l⟩,rfl⟩,k,w⟩
      exact ⟨⟨e,m,rfl⟩,l,k,w⟩
    · rintro ⟨⟨e,m,rfl⟩,l,k,w⟩
      exact ⟨⟨e,⟨m,l⟩,rfl⟩,k,w⟩
  · rename_i h
    simp [h]

def NoTrigger (f : File) (c : Moment) :=
  Agreed f c → ∀ e ∈ f.events, e.time.through c=true → ¬Enough f e.time

theorem absent_iff (f c) : trigger f c=none ↔ NoTrigger f c := by
  unfold trigger NoTrigger
  rw [←signed_iff]
  split
  · rename_i h
    have map (z : Option (Item Action)) : z.map Item.time=none ↔ z=none := by cases z <;> simp
    simp only [h,true_implies,map,Trace.missing,posted_iff,
      and_imp,ne_eq,test_iff]
  · rename_i h
    simp [h]

theorem unique {f c t u} (a : FirstAt f c t) (b : FirstAt f c u) : t=u := by
  obtain ⟨_,⟨x,m,rfl⟩,l,p,r⟩ := a
  obtain ⟨_,⟨y,n,rfl⟩,k,q,s⟩ := b
  exact antisym (r _ n k q) (s _ m l p)

theorem later {f c d t} (h : c.through d=true) (a : FirstAt f c t) : FirstAt f d t := by
  obtain ⟨⟨eq,txt,ok⟩,m,k,v,l⟩ := a
  refine ⟨⟨eq,txt,?_⟩,m,trans k h,v,?_⟩
  · obtain ⟨p,q,r,s,i,j,w,u,z⟩ := ok
    exact ⟨p,q,r,s,i,j,w,trans u h,z⟩
  · intro y n _ g
    by_cases u : y.time.through c=true
    · exact l y n u g
    simp only [Moment.through_iff] at u k ⊢
    omega



theorem paid_eq (f : File) {t c : Moment} (h : t.through c=true) :
    paid f t=amountAt f.toBook c t := by
  unfold paid amountAt posted
  induction f.events with
  | nil => rfl
  | cons e xs ih =>
    cases w : e.time.through c with
    | true =>
      cases q : e.what <;> simp only [List.filter,w,if_true,money,q,volume,ih]
    | false =>
      have no : e.time.through t≠true := fun r => by
        have := trans r h
        simp [w] at this
      cases q : e.what <;> simp [List.filter,w,money,q,volume,no,ih]


theorem together_iff {f : File} {c t} (mode : f.proposedLink=.together)
    (h : t.through c=true) : Enough f t ↔ Conditions f.toBook c t := by
  have eq := paid_eq f h
  unfold paid amountAt at eq
  simp only [Enough,mode,Paid,Act,Conditions,←received_iff,eq]
  constructor
  · rintro ⟨d,p,a⟩
    refine ⟨d,p,?_⟩
    intro x m
    obtain ⟨e,n,k,g⟩ := a x m
    exact ⟨e,n,trans k h,k,g⟩
  · rintro ⟨d,p,a⟩
    refine ⟨d,p,?_⟩
    intro x m
    obtain ⟨e,n,_,k,g⟩ := a x m
    exact ⟨e,n,k,g⟩

end Dogma.Mercy.WaiverPaths
