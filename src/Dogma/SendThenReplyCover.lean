import Dogma.SendThenReply
import Dogma.AssumedThirdSurety
import Dogma.NoticeBasis



set_option autoImplicit false
namespace Dogma.SendThenReply
open Personal.NewParty Assumption.Protection Life.Surety
open Assumption.Protection.Backup

abbrev Receipts := Exact.Answer → Delivery

def unreported : Receipts := fun _ => .unknown

def mail (f : File) (d : Receipts) : Mail := ⟨f.security.ref.creditor,d⟩

def review (m : Membership) (r : Rule) (v : OldReading)
    (f : File) (p : Papers) (d : Receipts) : Option Backup.Answer :=
  (point f).bind fun q =>
    if simple f && matchesNotice f p q && f.atTime.through f.seen then
      (assess m r p.course f.atTime (mail f d) p.early p.later).map fun s =>
        result v q (value s)
    else none

def InScope (f : File) (p : Papers) (q : Point) : Prop :=
  Valid f q ∧ simple f = true ∧ Here f p q ∧ f.atTime.through f.seen = true

theorem review_iff (m r v f p d z) :
    review m r v f p d = some z ↔
      ∃ q s, InScope f p q ∧ Grounds m r p.course f.atTime (mail f d) p.early p.later s ∧
        result v q (value s) = z := by
  simp only [InScope,←extract,←located,←assess_iff]
  cases a : point f with
  | none => simp [review,a]
  | some q =>
    simp only [review,a,Option.bind,Option.some.injEq]
    by_cases g : (simple f && matchesNotice f p q && f.atTime.through f.seen) = true
    · simp only [if_pos g,Option.map_eq_some']
      simp only [Bool.and_eq_true] at g
      simp [and_assoc,g.1.1,g.1.2,g.2]
    · simp only [if_neg g]
      simp only [Bool.and_eq_true] at g
      exact iff_of_false (by simp) (by
        rintro ⟨_,_,⟨rfl,h,k,t⟩,_⟩
        exact g ⟨⟨h,k⟩,t⟩)

theorem at_point (m r v f p d q) (h : InScope f p q) :
    review m r v f p d =
      (assess m r p.course f.atTime (mail f d) p.early p.later).map
        (fun s => result v q (value s)) := by
  obtain ⟨a,b,c,t⟩ := h
  simp [review,(extract ..).mpr a,b,(located ..).mpr c,t]


theorem incoming_iff (m r v f p d) :
    (∃ z, review m r v f p d = some z ∧ z.incoming = some true) ↔
    (∃ q, InScope f p q) ∧ Exact.Ordered p.course f.atTime ∧ Causal (mail f d) p.later ∧
      Approved m r p.course f.atTime (mail f d) p.early p.later := by
  constructor
  · rintro ⟨z,h,k⟩
    obtain ⟨q,s,j,g,rfl⟩ := (review_iff ..).mp h
    cases s with
    | gone | waiting => simp [result,value] at k
    | stays => exact ⟨⟨q,j⟩,g⟩
  rintro ⟨⟨q,j⟩,g⟩
  exact ⟨_,(review_iff ..).mpr ⟨q,.stays,j,g,rfl⟩,rfl⟩


theorem positive_limit_iff (m r v f p d n) (hn : 0 < n) :
    (∃ z, review m r v f p d = some z ∧ z.maximum = some n) ↔
    ∃ q s, InScope f p q ∧ Grounds m r p.course f.atTime (mail f d) p.early p.later s ∧
      q.limit = n ∧ ((q.old = true ∧ v = .byPerson) ∨ s = .stays) := by
  have hv (s : Status) : value s = some true ↔ s = .stays := by cases s <;> decide
  constructor
  · rintro ⟨z,h,k⟩
    obtain ⟨q,s,j,g,rfl⟩ := (review_iff ..).mp h
    rw [sameLimit _ _ _ n hn,hv] at k
    exact ⟨q,s,j,g,k⟩
  rintro ⟨q,s,j,g,k⟩
  refine ⟨_,(review_iff ..).mpr ⟨q,s,j,g,rfl⟩,?_⟩
  rw [sameLimit _ _ _ n hn,hv]
  exact k

theorem bounded (m r v f p d z n) (h : review m r v f p d = some z)
    (k : z.maximum = some n) :
    ∃ q, InScope f p q ∧ n ≤ q.balance ∧
      ∀ b, f.security.instrument.principalLimit = some b → n ≤ b := by
  obtain ⟨q,s,j,_,rfl⟩ := (review_iff ..).mp h
  exact ⟨q,j,maximum f q v (value s) n ((extract ..).mpr j.1) k⟩



def inspect (m : Membership) (r : Rule) (v : OldReading)
    (f : Basis.File) (d : Receipts) : Option (List (Option (Status × Status))) :=
  (Basis.current f).toOption.bind fun j =>
    if Basis.verify f j then
      some ((Basis.candidates m f.course f.approval).map fun g =>
        (assess m r f.course f.cut ⟨f.pact.ref.creditor,d⟩
          [Basis.prior .clearOnly f.course f.approval g] f.replies).map
            fun s => (Basis.oldStatus v j s,s))
    else none

theorem inspect_iff (m r v f d old s) :
    (∃ ys, inspect m r v f d = some ys ∧ some (old,s) ∈ ys) ↔
    ∃ j g, Basis.current f = .ok j ∧ Basis.linked f = true ∧
      j.finding = .transferred ∧ j.mode ≠ .originalOnly ∧
      j.effective = some (Cession.Archive.clock f.course.transfer) ∧
      g ∈ Basis.candidates m f.course f.approval ∧
      Grounds m r f.course f.cut ⟨f.pact.ref.creditor,d⟩
        [Basis.prior .clearOnly f.course f.approval g] f.replies s ∧
      old = Basis.oldStatus v j s := by
  cases h : Basis.current f with
  | error _ => simp [inspect,h,Except.toOption]
  | ok j =>
    cases b : Basis.verify f j <;>
      simp [inspect,h,b,Except.toOption,List.mem_map,Option.map_eq_some',assess_iff]
    · intro l a n t
      have u : Basis.verify f j = true := by simp [Basis.verify,l,a,n,t]
      rw [b] at u
      contradiction
    · simp only [Basis.verify,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc] at b
      simp [b.1,b.2.1,b.2.2.1,b.2.2.2,eq_comm (a := old)]

end Dogma.SendThenReply
