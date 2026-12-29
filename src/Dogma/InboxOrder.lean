import Dogma.InboxOne
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated Aligned)
open Bundle.Standard (Mark marks fitsAt consistentAt)




def Same (xs ys : List Mark) := ∀ m, m ∈ xs ↔ m ∈ ys

theorem reorder (xs ys : List Mark) (eq : Same xs ys)
    (p : consistentAt xs=true) (q : consistentAt ys=true) :
    firstMark xs=firstMark ys := by
  cases a : firstMark xs with
  | none =>
    apply Eq.symm;rw [empty]
    cases ys with
    | nil => rfl
    | cons u us =>
      have m := (eq u).mpr (List.mem_cons_self ..)
      rw [(empty _).mp a] at m
      contradiction
  | some x =>
    obtain ⟨j,k⟩ := start _ _ a
    have i := (eq x).mp j
    cases b : firstMark ys with
    | none =>
      rw [(empty _).mp b] at i
      contradiction
    | some y =>
      obtain ⟨e,f⟩ := start _ _ b
      have l := k _ ((eq _).mpr e)
      have r := f _ i
      have time : x.1=y.1 := by
        simp only [Moment.through_iff] at l r
        obtain ⟨⟨x1,x2⟩,x3⟩ := x
        obtain ⟨⟨y1,y2⟩,y3⟩ := y
        simp only [Moment.mk.injEq] at *
        omega
      have stable : (∃ w ∈ xs, w.2=true) ↔ ∃ w ∈ ys, w.2=true := by
        constructor
        · rintro ⟨w,m,h⟩;exact ⟨w,(eq _).mp m,h⟩
        · rintro ⟨w,m,h⟩;exact ⟨w,(eq _).mpr m,h⟩
      have value := Bool.eq_iff_iff.mpr ((firstTrue a p).trans (stable.trans (firstTrue b q).symm))
      exact congrArg some (Prod.ext time value)

theorem stable (t : Moment) (xs ys : List Rated)
    (same : ∀ x, x ∈ xs ↔ x ∈ ys)
    (p : ∀ v, consistentAt (marks t v xs)=true)
    (q : ∀ v, consistentAt (marks t v ys)=true) :
    digest t xs=digest t ys := by
  have fixed (v : Trigger) : on t v xs=on t v ys := by
    refine reorder _ _ ?_ (p v) (q v)
    intro m
    simp only [Bundle.Standard.dated,same]
  unfold digest
  rw [fixed .dispatch,fixed .delivery]



theorem sameHearing (i s r q xs ys) (p : Admissible s xs) (w : Admissible r ys)
    (cut : r.asOf=s.asOf) (same : ∀ x, x ∈ xs ↔ x ∈ ys) :
    packetAt i s q xs=packetAt i r q ys := by
  have h := stable s.asOf _ _ same
    (fun v => (Bundle.Standard.possible _).mpr (p.2 v))
    (fun v => by rw [←cut];exact (Bundle.Standard.possible _).mpr (w.2 v))
  unfold packetAt
  rw [cut,h]

end Dogma.Repeat.Immediate.SeriesLink.Inbox
