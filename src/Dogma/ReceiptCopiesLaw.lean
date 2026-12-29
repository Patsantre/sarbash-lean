import Dogma.ReceiptCopies
set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition.Copies
open Receipt Later

def withProof (a : Ledger) (b : Bond) (xs : List Entry) :=
  xs.filter (covered a b)

def withoutProof (a : Ledger) (b : Bond) (xs : List Entry) :=
  xs.filter (fun e => !covered a b e)

theorem certified_iff (a b xs e) :
    e ∈ withProof a b xs ↔ e ∈ xs ∧ Certified a b e := by
  simp only [withProof,List.mem_filter,covered_iff]

theorem partition (a b xs) :
    total (withProof a b xs) + total (withoutProof a b xs) = total xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    unfold withProof withoutProof at *
    cases k : covered a b e <;> simp [k,total] <;> omega

theorem noDouble {u a x} (h : audit u a=some x) (v) :
    let yes := withProof a x.base a.entries
    let missing := withoutProof a x.base a.entries
    total yes + total missing + (body v a x).left = x.base.units ∧
    total yes ≤ total a.entries ∧
    Received x.base a.file.cut (a.entries.map Entry.paid) (total a.entries) := by
  obtain ⟨n,m⟩ := money ((audit_iff ..).mp h) v
  exact ⟨by rw [partition];exact m, Nat.le.intro (partition ..),n⟩

theorem copies (a b : Ledger) (p : Bond)
    (same : ∀ e∈a.entries, Certified a p e ↔ Certified b p e) :
    withProof a p a.entries=withProof b p a.entries := by
  suffices f : ∀ xs : List Entry, (∀ e∈xs, Certified a p e ↔ Certified b p e) →
      withProof a p xs=withProof b p xs from f _ same
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons e es ih =>
    intro z
    have c := Bool.eq_iff_iff.mpr ((covered_iff a p e).trans
      ((z e (.head _)).trans (covered_iff b p e).symm))
    have tail := ih fun e' m => z e' (.tail _ m)
    unfold withProof at *
    cases q : covered b p e <;> simp [c,q,tail]

theorem duty {u a x e r} (h : audit u a=some x) (m : (e,r) ∈ a.entries.zip x.reports)
    (v : When) :
    let s := Series.context a.file e r
    (remainingNeed v a x e r).signed=true ↔
    (Asked s ∨ Mark s a.file.mode ∨ v=.ongoing ∧ LaterRequest s) ∧
      r.seen.signed=false ∧ ¬ Certified a x.base e :=
  signature ((audit_iff ..).mp h) m v

def inspect (u : Relation) (v : When) (a : Ledger) :=
  (audit u a).map fun x =>
    (body v a x, total (withProof a x.base a.entries),total (withoutProof a x.base a.entries),
      (a.entries.zip x.reports).map fun t => remainingNeed v a x t.1 t.2)

theorem public_balance {u v a s n m needs}
    (h : inspect u v a=some (s,n,m,needs)) :
    read u v a=some s ∧ n+m=total a.entries ∧ n+m+s.left=s.original.units := by
  rw [inspect,Option.map_eq_some'] at h
  obtain ⟨x,k,z⟩ := h
  simp only [Prod.mk.injEq] at z
  obtain ⟨rfl,rfl,rfl,rfl⟩ := z
  exact ⟨by rw [read,k];rfl,partition ..,(noDouble k v).1⟩

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition.Copies
