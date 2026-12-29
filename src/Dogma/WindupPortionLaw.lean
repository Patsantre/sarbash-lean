import Dogma.WindupPortionBridge
set_option autoImplicit false
namespace Dogma.Windup.Portions.Law
open Cession Cession.Mail





def cap (f : File) : Bool :=
  match f.sale.cause with
  | .statute _ _ _ n => decide (n ≤ (rest f.first).units)
  | _ => false

def scope (f : File) :=
  let q := f.first
  let m := f.sale.move
  valid q && q.obligation == f.asset.b && q.entry.entity == f.asset.b.creditor &&
  status q.entry f.closeAt f.seenAt == .ended && m.date.earlier q.entry.when &&
  q.settled.all (fun x => x.time.earlier m.date) &&
  m.next != m.debtor && cap f && f.residual == .yes && m.id != q.entry.id &&
  Trace.ordered (documents f) &&
  (documents f).all (fun p => p.uid != m.id && p.uid != q.entry.id) &&
  (monetary f.asset.b.object && f.asset.b.conduct == .doAct) && f.later.all (proper f)

def Scope (f : File) :=
  let q := f.first
  let m := f.sale.move
  Record q ∧ q.obligation = f.asset.b ∧ q.entry.entity = f.asset.b.creditor ∧
  Closed q.entry f.closeAt f.seenAt ∧ m.date.earlier q.entry.when = true ∧
  (∀ x ∈ q.settled, x.time.earlier m.date = true) ∧ m.next ≠ m.debtor ∧
  (∃ named occurred p n, f.sale.cause = .statute named occurred p n ∧ n ≤ (rest q).units) ∧
  f.residual = .yes ∧ m.id ≠ q.entry.id ∧ Trace.Admissible (documents f) ∧
  (∀ p ∈ documents f, p.uid ≠ m.id ∧ p.uid ≠ q.entry.id) ∧
  (∃ k, f.asset.b.object = .money k) ∧ f.asset.b.conduct = .doAct ∧ ∀ p ∈ f.later, Proper f p

theorem scope_iff (f) : scope f = true ↔ Scope f := by
  have exp : cap f = true ↔
      ∃ a b p n, f.sale.cause = .statute a b p n ∧ n ≤ (rest f.first).units := by
    cases q : f.sale.cause <;> simp [cap,q,and_assoc]
  have obj : monetary f.asset.b.object = true ↔ ∃ k, f.asset.b.object = .money k := by
    cases f.asset.b.object <;> simp [monetary]
  simp only [scope,Scope,Bool.and_eq_true,records,completed,beq_iff_eq,bne_iff_ne,exp,obj,
    Trace.ordered_iff,List.all_eq_true,proper_iff,and_assoc]

def atSale (f : File) :=
  change (right f.first f.asset) f.sale f.seenAt f.allowed

def Acquired (f : File) (s : Share) :=
  Change (right f.first f.asset) f.sale f.seenAt f.allowed s

def fromAct (f : File) : Option (List Answer) := do
  guard (scope f)
  let s ← atSale f
  return (paths f f.later).map (attach s)

def Supported (f : File) (r : Answer) :=
  Scope f ∧ Acquired f r.initial ∧ Correct f f.later r.entries ∧
  Balances r.initial.prior.b.units (sum Line.kept r.entries) r.old ∧
  Balances r.initial.acquired.b.units (sum Line.bought r.entries) r.buyer

theorem licensed (f s) : atSale f = some s ↔ Acquired f s := change_iff ..

theorem fromAct_iff (f r) :
    (∃ ys, fromAct f = some ys ∧ r ∈ ys) ↔ Supported f r := by
  have openAt (ys) : fromAct f = some ys ↔
      Scope f ∧ ∃ s, Acquired f s ∧ (paths f f.later).map (attach s) = ys := by
    cases h : scope f <;> simp [fromAct,guard,h,← scope_iff,Option.bind_eq_some,licensed]
  constructor
  · rintro ⟨ys,e,m⟩
    obtain ⟨c,s,h,rfl⟩ := (openAt _).mp e
    obtain ⟨xs,a,rfl⟩ := List.mem_map.mp m
    exact ⟨c,h,(paths_iff ..).mp a,(settle_iff ..).mp rfl,(settle_iff ..).mp rfl⟩
  rintro ⟨c,h,a,p,q⟩
  refine ⟨_,(openAt _).mpr ⟨c,r.initial,h,rfl⟩,List.mem_map.mpr ⟨r.entries,(paths_iff ..).mpr a,?_⟩⟩
  simp only [attach,(settle_iff ..).mpr p,(settle_iff ..).mpr q]

theorem size {f r} (h : Supported f r) :
    ∃ n, f.sale.cause = .statute true true f.sale.move.next n ∧ 0 < n ∧
      n ≤ (rest f.first).units ∧ r.initial.acquired.b.units = n ∧
      r.initial.prior.b.units = (rest f.first).units - n := by
  obtain ⟨a,b,p,n,q,k⟩ := h.1.2.2.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,t,u,_,v,j,_⟩ := h.2.1
  rw [q] at t u v j
  obtain ⟨rfl,rfl,rfl⟩ := t
  have m : count (right f.first f.asset) (.statute true true f.sale.move.next n) = n :=
    Nat.min_eq_right k
  rw [m] at u v j
  exact ⟨n,q,u,k,by rw [j],by rw [v];rfl⟩


def evaluate (f : File) :=
  match f.sale.cause with
  | .statute .. => fromAct f
  | _ => Portions.inspect f

theorem unchanged {f : File} {c} (a : f.sale.cause = .agreement c) :
    evaluate f = Portions.inspect f := by simp [evaluate,a]

theorem evaluate_iff (f r) :
    (∃ ys, evaluate f = some ys ∧ r ∈ ys) ↔ Allowed f r ∨ Supported f r := by
  constructor
  · intro h
    unfold evaluate at h
    cases w : f.sale.cause <;> rw [w] at h
    all_goals first | exact Or.inl ((possible ..).mp h) | exact Or.inr ((fromAct_iff ..).mp h)
  rintro (h|h)
  · obtain ⟨c,k,_⟩ := h.1.1
    rw [unchanged k]
    exact (possible ..).mpr h
  obtain ⟨n,j,_⟩ := size h
  simpa [evaluate,j] using (fromAct_iff ..).mpr h

end Dogma.Windup.Portions.Law
