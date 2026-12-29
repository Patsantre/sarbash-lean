import Dogma.RecourseFractionTests



set_option autoImplicit false
namespace Dogma.Plural.ShareBack.Contract
open Passive
structure Deed where
  duty : File
  payer : Person
  startAt : Moment
  terms : Pact
  deriving Repr, DecidableEq
structure Acceptance where
  who : Person
  signed : Moment
  deed : Deed
  deriving Repr, DecidableEq

def allParties (d : Deed) (xs : List Acceptance) :=
  d.duty.group.payers.ids.all fun p => xs.any fun a =>
    a.who==p && a.deed==d && a.signed.through d.startAt

theorem assent (d xs) :
    allParties d xs=true ↔ ∀ p∈d.duty.group.payers.ids,∃ a∈xs,
      a.who=p ∧ a.deed=d ∧ a.signed.through d.startAt=true := by
  simp [allParties,List.all_eq_true,List.any_eq_true,and_assoc]

theorem noHolder {d xs k u z} (ok : Frame d.duty) (holder : k∈d.duty.group.holders.ids) :
    allParties d (⟨k,u,z⟩::xs) = allParties d xs := by
  apply Bool.eq_iff_iff.mpr
  rw [assent,assent]
  constructor
  · intro h p m
    obtain ⟨a,g,q,n,t⟩ := h p m
    rcases List.mem_cons.mp g with rfl|w
    · have e : k=p := q
      exact (ok.2.2.1 p m (e ▸ holder)).elim
    exact ⟨a,w,q,n,t⟩
  · intro h p m
    obtain ⟨a,g,q,n,t⟩ := h p m
    exact ⟨a,List.mem_cons.mpr (.inr g),q,n,t⟩

def accord (d : Deed) (xs : List Acceptance) : Accord :=
  ⟨d.duty.key,d.duty.deal,d.startAt,d.payer,allParties d xs,d.terms⟩

def insideTransfer (f : File) (t : Moment) (e : Step) :=
  e.time.through t && e.deal == f.deal && e.what.which == f.key &&
    match e.what.act with
    | .paid p q _ n => internal f .payers p q && decide (0 < n)
    | _ => false

theorem occurred (f t e) : insideTransfer f t e=true ↔
    e.time.through t=true ∧ e.deal=f.deal ∧ e.what.which=f.key ∧
      ∃ p q o n,e.what.act=.paid p q o n ∧ p∈f.group.payers.ids ∧
        q∈f.group.payers.ids ∧ p≠q ∧ 0<n := by
  cases h : e.what.act <;> simp [insideTransfer,h,Plural.inside,File.side,and_assoc]

def gate (b : Debt) (t : Moment) (es : List Step) (d : Deed) (xs : List Acceptance) :=
  b.file==d.duty && b.file.group.payers.member d.payer && d.startAt.through t &&
    allParties d xs && es.all fun e => !insideTransfer b.file t e

theorem gate_iff (b t es d xs) : gate b t es d xs=true ↔
    b.file=d.duty ∧ d.payer∈b.file.group.payers.ids ∧ d.startAt.through t=true ∧
    (∀ p∈d.duty.group.payers.ids,∃ a∈xs,
      a.who=p ∧ a.deed=d ∧ a.signed.through d.startAt=true) ∧
    ∀ e∈es,insideTransfer b.file t e=false := by
  simp [gate,List.all_eq_true,Parties.member_iff,assent,and_assoc]

def inside (b : Debt) (t : Moment) (es : List Step) (d : Deed) (xs : List Acceptance)
    (own : Evidence) :=
  if gate b t es d xs then calculate b d.payer t es own (.set (accord d xs)) else none

def pair (b : Debt) (t : Moment) (es : List Step) (d : Deed) (xs : List Acceptance)
    (q : Person) (own : Bool) :=
  if gate b t es d xs then Pair.agree b d.payer q es t (accord d xs) own else none

theorem special (b t es d xs own v) : inside b t es d xs own=some v ↔
    gate b t es d xs=true ∧ calculate b d.payer t es own (.set (accord d xs))=some v := by
  cases h : gate b t es d xs <;> simp [inside,h]

theorem two (b t es d xs q own v) : pair b t es d xs q own=some v ↔
    gate b t es d xs=true ∧ Pair.agree b d.payer q es t (accord d xs) own=some v := by
  cases h : gate b t es d xs <;> simp [pair,h]

theorem prior {b : Debt} {t es d xs e} (m : e∈es) (h : insideTransfer b.file t e=true)
    (u : Evidence) (q : Person) (own : Bool) :
    inside b t es d xs u=none ∧ pair b t es d xs q own=none := by
  have a : gate b t es d xs=false := by
    apply Bool.eq_false_iff.mpr
    intro w
    have k := ((gate_iff ..).mp w).2.2.2.2 e m
    rw [h] at k
    contradiction
  simp [inside,pair,a]

theorem work {b t es d xs e us} (h : inside b t es d xs e=some (.duties us)) :
    e=.yes ∧ Trace.Admissible es ∧ Ready b ∧
    b.file.face≤received b (Trace.snapshot es b.file.deal t) ∧
    ∃ ys,d.terms=.personal ys ∧
      Named.Same (b.file.group.payers.ids.filter (fun x => x != d.payer)) ys us ∧
      rightParties b.file d.payer us=true := by
  have w := ((special ..).mp h).2
  unfold calculate at w
  cases ord : report b t es with
  | none => simp [ord] at w
  | some z =>
    cases g : single b z d.payer <;> cases e <;> simp [ord,g] at w
    obtain ⟨_,ys,n,r⟩ := (kinds ..).mp w
    unfold report at ord
    split at ord
    · rename_i m
      cases ord
      have h := (single_iff ..).mp g
      have ok := (Bool.and_eq_true ..).mp m
      exact ⟨rfl,(Trace.ordered_iff ..).mp ok.2,h.1,h.2.2.1,ys,n,r⟩
    contradiction
end Dogma.Plural.ShareBack.Contract
