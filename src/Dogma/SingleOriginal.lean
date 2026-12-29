import Dogma.ReceiptByPosition



set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition
open Receipt Later

inductive Relation where | earlier | referenceFirst
  deriving Repr,DecidableEq

def verify (u : Relation) (a : Ledger) :=
  match u with
  | .earlier => Ordered.check a
  | .referenceFirst => check a

theorem book {u a x} (h : verify u a=some x) : Tracked a x := by
  apply (check_iff ..).mp
  cases u
  · exact old h
  · exact h

def back (x : Book) (r : Report) :=
  r.mentioned.any (fun k => x.reports.any (fun s => s.delivered == some k))

def Delivered (x : Book) (r : Report) :=
  ∃ k, r.mentioned=some k ∧ ∃ s ∈ x.reports, s.delivered=some k

theorem back_iff (x r) : back x r=true ↔ Delivered x r := by
  cases h : r.mentioned <;> simp [back,Delivered,h,Option.any,List.any_eq_true]

def remainingNeed (v : When) (a : Ledger) (x : Book) (e : Entry) (r : Report) :=
  let n := pending v a x.base e r
  {n with original:=n.original && !back x r}

theorem signed {u a x e r} (h : verify u a=some x) (m : (e,r) ∈ a.entries.zip x.reports)
    (v : When) :
    let s := Series.context a.file e r
    (remainingNeed v a x e r).signed = true ↔
      (Asked s ∨ Mark s a.file.mode ∨ v = .ongoing ∧ LaterRequest s) ∧
      r.seen.signed=false ∧ ¬ Certified a x.base e :=
  signature (book h) m v

theorem separate (v a x e r) :
    (remainingNeed v a x e r).signed=(pending v a x.base e r).signed ∧
    (remainingNeed v a x e r).lossMark=(pending v a x.base e r).lossMark ∧
    ((remainingNeed v a x e r).original=true ↔
      r.duty.need.original=true ∧ r.delivered=none ∧ ¬ Delivered x r) := by
  cases h : r.delivered <;>
    simp [remainingNeed,pending,Series.now,openDuties,h,←back_iff,and_assoc]

def body (v : When) (a : Ledger) (x : Book) : Active.Status :=
  {status v a x with confirm:=(a.entries.zip x.reports).any fun p => Series.anyOpen (remainingNeed v a x p.1 p.2)}

def read (u : Relation) (v : When) (a : Ledger) :=
  (verify u a).map (body v a)

def Pending (v : When) (a : Ledger) (x : Book) :=
  ∃ e r, (e,r) ∈ a.entries.zip x.reports ∧
    ((pending v a x.base e r).signed=true ∨ (pending v a x.base e r).lossMark=true ∨
     ((pending v a x.base e r).original=true ∧ ¬ Delivered x r))

theorem open_iff (v a x) : (body v a x).confirm=true ↔ Pending v a x := by
  simp only [body,Pending,List.any_eq_true,Series.anyOpen,remainingNeed,
    Bool.or_eq_true,Bool.and_eq_true,←back_iff]
  constructor
  · rintro ⟨⟨e,r⟩,k,h⟩
    exact ⟨e,r,k,by simpa [or_assoc,or_left_comm,or_comm] using h⟩
  · rintro ⟨e,r,k,h⟩
    exact ⟨(e,r),k,by simpa [or_assoc,or_left_comm,or_comm] using h⟩

def Proper (u : Relation) (a : Ledger) (x : Book) :=
  match u with
  | .earlier => Ordered.Tracked a x
  | .referenceFirst => Tracked a x

theorem read_iff (u v a z) : read u v a=some z ↔
    ∃ x, Proper u a x ∧
    z.original=x.base ∧ total a.entries + z.left=x.base.units ∧
    (z.confirm=true ↔ Pending v a x) := by
  have k (x) : verify u a=some x ↔ Proper u a x := by
    cases u
    · exact Ordered.check_iff ..
    · exact check_iff ..
  rw [read,Option.map_eq_some']
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨x,(k x).mp h,rfl,(money (book h) v).2,open_iff ..⟩
  · rintro ⟨x,g,b,t,p⟩
    have h := (k x).mpr g
    have m : (body v a x).left=z.left :=
      Nat.add_left_cancel ((money (book h) v).2.trans t.symm)
    have c : (body v a x).confirm=z.confirm := Bool.eq_iff_iff.mpr ((open_iff ..).trans p.symm)
    have j : (body v a x).original=z.original := b.symm
    refine ⟨x,h,?_⟩
    generalize body v a x = y at m c j ⊢
    cases y; cases z
    simp_all only [Active.Status.mk.injEq,and_self]

theorem sameMoney {u a x} (h : verify u a=some x) (v) :
    (body v a x).left=(status v a x).left ∧
    Received x.base a.file.cut (a.entries.map Entry.paid) (total a.entries) ∧
    total a.entries + (body v a x).left = x.base.units := ⟨rfl,money (book h) v⟩

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition
