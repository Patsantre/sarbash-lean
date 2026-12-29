import Dogma.BurdenPortionsNet



set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Plural.BurdenSeveral.Portions
open External.Schedule ShareBack Fraction Insolvent

theorem oneHolder {r} (g : AllPaid r) (p q j k w u)
    (m : w∈External.entries r.x p j) (n : u∈External.entries r.x q k)
    (e : w.uid=u.uid) : w=u ∧ j=k := by
  have t := Trace.unique_id (participants g).2.1.2.2.2.2.2.1
    (List.mem_filter.mp m).1 (List.mem_filter.mp n).1 e
  subst u
  have no : External.toAll r.x.c≠true := by simp [g.distinctRights]
  have a := ((External.inPool ..).mp m).2.2.2.2.2.resolve_left no
  have b := ((External.inPool ..).mp n).2.2.2.2.2.resolve_left no
  exact ⟨rfl,a.symm.trans b⟩

theorem oneReceipt {a} (h : Eligible a) (p q e u)
    (m : e∈a.r.internal) (n : u∈a.r.internal) (same : e.uid=u.uid)
    (v : 0<fromStep (origin a.r) a.cut p e) (w : 0<fromStep (origin a.r) a.cut q u) :
    e=u ∧ p=q ∧ e.uid∉External.ids a.r.x := by
  have z := Trace.unique_id h.paid.ordered m n same
  subst u
  exact ⟨rfl,(ShareBack.unique_account _ _ _ _ _ _ _ _ v w).2,h.verified.separate e m⟩

theorem fromReceipts {a : Dossier} (h : Eligible a) (p : Person)
    (m : p ∈ Expense.names a.r) :
    back a p = repaid (Expense.duty a.r) a.r.payer p a.r.x.asOf a.cut
      (a.receipts.map Receipt.row) := by
  rw [h.verified.same]
  change repaid (Expense.duty a.r) a.r.payer p a.r.x.asOf a.cut a.r.internal = repaid _ _ _ _ _ (a.r.internal.filter (used a))
  generalize a.r.internal = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases v : used a e with
    | true => simp only [List.filter,v,repaid,ih]
    | false =>
      have z : fromStep (origin a.r) a.cut p e = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro pos
        have fact : used a e=true := List.any_eq_true.mpr ⟨p,m,decide_eq_true pos⟩
        rw [v] at fact
        contradiction
      change ShareBack.contribution (Expense.duty a.r) a.r.payer p a.r.x.asOf a.cut e=0 at z
      simp only [List.filter,v,repaid,z,Nat.zero_add,ih]

theorem twoReturns {a z p q} (h : splitLoss a=some z) (o : collect a p=some q) :
    let creditedTo := fun j => repaid (Expense.duty a.r) a.r.payer j a.r.x.asOf a.cut
      (a.receipts.map Receipt.row)
    z.each.total + creditedTo a.endOf.openFor = (Expense.duty a.r).face ∧
    q.total + creditedTo p*q.count=z.each.total ∧ p≠a.endOf.openFor ∧ p≠a.r.payer := by
  obtain ⟨g,k⟩ := (split_iff ..).mp h
  obtain ⟨i,m,_,_,b,c⟩ := (net_iff h ..).mp o
  rw [k.people,List.mem_filter] at i
  dsimp only
  rw [←fromReceipts g p i.1,←fromReceipts g _ (originOfLoss g).2.1,c]
  exact ⟨k.total,b,(bne_iff_ne ..).mp i.2,m⟩

end Dogma.Plural.BurdenSeveral.Portions
