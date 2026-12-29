import Dogma.MercyNotice
set_option autoImplicit false
namespace Dogma.Mercy.Notice
open Forgiveness




structure Sheet where
  forgiven : Nat
  received : Nat
  stillDue : Nat
  excess : Nat
  deriving DecidableEq, Repr

def measure (n before total limit : Nat) : Sheet :=
  let r := min (n-before) limit
  let a := settle (n-r) total
  ⟨r,a.credited,a.openAmount,a.extra⟩

def Accounting (n before total limit : Nat) (z : Sheet) :=
  z.forgiven≤n-before ∧ z.forgiven≤limit ∧ (z.forgiven=n-before ∨ z.forgiven=limit) ∧
  z.forgiven+z.received+z.stillDue=n ∧ z.received+z.excess=total ∧
  (z.stillDue=0 ∨ z.excess=0)

theorem arithmetic (n i u k z) : measure n i u k=z ↔ Accounting n i u k z := by
  cases z; simp only [measure,Accounting,settle,Sheet.mk.injEq];omega

theorem earlierCredit (n i u k) (h : i≤u) :
    min n i ≤ (measure n i u k).received := by simp [measure,settle];omega

inductive Assessment where | final | provisional
  deriving Repr, DecidableEq

def since (v : Assessment) : Finding → Option Moment
  | .discharged t => some t
  | .pending t => if v=.provisional then some t else none
  | _ => none

theorem date (v f t) : since v f=some t ↔
    f=.discharged t ∨ (v=.provisional ∧ f=.pending t) := by
  cases v <;> cases f <;> simp [since]

structure Case where
  original : Bond
  notice : File
  amount : Nat
  paid : List (Item Delivery)
  deriving Repr, DecidableEq

def nonoverlap (a : Case) (e : Item Delivery) :=
  e.uid != a.notice.message.uid && a.notice.delivery != some e.time &&
    a.notice.mailed.all (fun w => e.uid != w.uid && e.time != w.time)

def figure (a : Case) (t : Moment) (sinceWhen : Option Moment) :=
  let n := a.original.units
  let u := volume a.original t a.paid
  match sinceWhen with
  | none => measure n 0 u 0
  | some when => if when.through t then measure n (volume a.original when a.paid) u a.amount
                 else measure n 0 u 0

def issue (v : Window) (s : Assessment) (a : Case) (cut seen : Moment) :=
  if cut.through seen && Trace.ordered a.paid && a.paid.all (nonoverlap a)
  then (readAt v a.original a.notice seen).map fun f => (f,figure a cut (since s f))
  else none

theorem figureAt (a t r) (h : r.through t=true) (z) :
    figure a t (some r)=z ↔ Accounting a.original.units (volume a.original r a.paid)
      (volume a.original t a.paid) a.amount z := by
  simp [figure,h,arithmetic]

theorem calculated (v s a c k f z) :
    issue v s a c k=some (f,z) ↔ c.through k=true ∧ Trace.Admissible a.paid ∧
    (∀ x ∈ a.paid,nonoverlap a x=true) ∧ readAt v a.original a.notice k=some f ∧
      figure a c (since s f)=z := by
  unfold issue
  split <;> rename_i h <;> simp only [Bool.and_eq_true,Trace.ordered_iff,
    List.all_eq_true,and_assoc] at h
  · simp only [Option.map_eq_some',Prod.mk.injEq]
    constructor
    · rintro ⟨_,d,rfl,u⟩;exact ⟨h.1,h.2.1,h.2.2,d,u⟩
    · rintro ⟨_,_,_,d,u⟩;exact ⟨_,d,rfl,u⟩
  · exact ⟨(fun z => by cases z),fun k => False.elim (h ⟨k.1,k.2.1,k.2.2.1⟩)⟩



def finalBalance (v : Window) (a : Case) (cut seen : Moment) :=
  (issue v .final a cut seen).map fun p =>
    (p.1,p.2.forgiven,p.2.stillDue,p.2.excess)

theorem finalEffect (v a c k t z)
    (ok : issue v .final a c k=some (.discharged t,z)) :
    (t.through c=true → Accounting a.original.units (volume a.original t a.paid)
       (volume a.original c a.paid) a.amount z) ∧
    (t.through c=false → z.forgiven=0) ∧
    (z.stillDue=0 ↔ z.forgiven+z.received=a.original.units) := by
  have h := ((calculated ..).mp ok).2.2.2.2
  simp only [since] at h
  cases e : t.through c
  · simp only [figure,e,Bool.false_eq_true,if_false] at h
    have r := (arithmetic ..).mp h
    have b := r.2.1
    have d := r.2.2.2.1
    simp;omega
  · have r := (figureAt a c t e z).mp h
    have d := r.2.2.2.1
    exact ⟨fun _ => r,by simp,by omega⟩



structure History where
  facts : Case
  through : Moment
  prior : Finding × Sheet
  deriving Repr, DecidableEq

def update (v : Window) (s : Assessment) (h : History) (c k : Moment)
    (more : List (Item Rejection)) :=
  if h.through.through k then
    let a := h.facts
    let g := {a.notice with mailed:=a.notice.mailed ++ more}
    issue v s {a with notice:=g} c k
  else none

theorem reconsider (v s h c k more) (t : h.through.through k=true) :
    update v s h c k more =
      issue v s {h.facts with notice:={h.facts.notice with mailed:=h.facts.notice.mailed ++ more}} c k :=
  by simp [update,t]

theorem idempotent (v s a c k z) (h : issue v s a c k=some z) :
    update v s ⟨a,k,z⟩ c k []=some z := by
  rw [reconsider _ _ _ _ _ _ (by simp [Moment.through])]
  simpa using h
end Dogma.Mercy.Notice
