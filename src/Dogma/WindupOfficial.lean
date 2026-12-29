import Dogma.WindupPortionLawProof



set_option autoImplicit false
namespace Dogma.Windup.Portions.Official
open Cession Cession.Mail
open Law (Acquired atSale licensed)

def withinSale (f : File) : Bool :=
  match f.sale.cause with
  | .auction _ _ _ n => decide (n ≤ (rest f.first).units)
  | .court .. => true
  | _ => false
def External (f : File) :=
  (∃ route act sold n, f.sale.cause = .auction route act sold n ∧ n ≤ (rest f.first).units) ∨
  ∃ ok rule p k, f.sale.cause = .court ok rule p k

def scope (f : File) :=
  let q := f.first
  let m := f.sale.move
  valid q && q.obligation == f.asset.b && q.entry.entity == f.asset.b.creditor &&
  status q.entry f.closeAt f.seenAt == .ended && m.date.earlier q.entry.when &&
  q.settled.all (fun x => x.time.earlier m.date) &&
  m.next != m.debtor && withinSale f && f.residual == .yes && m.id != q.entry.id &&
  Trace.ordered (documents f) &&
  (documents f).all (fun p => p.uid != m.id && p.uid != q.entry.id) &&
  (monetary f.asset.b.object && f.asset.b.conduct == .doAct) && f.later.all (proper f)

def Scope (f : File) :=
  let q := f.first
  let m := f.sale.move
  Record q ∧ q.obligation = f.asset.b ∧ q.entry.entity = f.asset.b.creditor ∧
  Closed q.entry f.closeAt f.seenAt ∧ m.date.earlier q.entry.when = true ∧
  (∀ x ∈ q.settled, x.time.earlier m.date = true) ∧ m.next ≠ m.debtor ∧
  External f ∧
  f.residual = .yes ∧ m.id ≠ q.entry.id ∧ Trace.Admissible (documents f) ∧
  (∀ p ∈ documents f, p.uid ≠ m.id ∧ p.uid ≠ q.entry.id) ∧
  (∃ k, f.asset.b.object = .money k) ∧ f.asset.b.conduct = .doAct ∧ ∀ p ∈ f.later, Proper f p

theorem scope_iff (f) : scope f = true ↔ Scope f := by
  have exp : withinSale f = true ↔ External f := by
    cases q : f.sale.cause <;> simp [withinSale,External,q,and_assoc]
  have obj : monetary f.asset.b.object = true ↔ ∃ k, f.asset.b.object = .money k := by
    cases f.asset.b.object <;> simp [monetary]
  simp only [scope,Scope,Bool.and_eq_true,records,completed,beq_iff_eq,bne_iff_ne,exp,obj,
    Trace.ordered_iff,List.all_eq_true,proper_iff,and_assoc]

def fromAct (f : File) : Option (List Answer) := do
  guard (scope f)
  let s ← atSale f
  return (paths f f.later).map (attach s)

def Supported (f : File) (r : Answer) :=
  Scope f ∧ Acquired f r.initial ∧ Correct f f.later r.entries ∧
  Balances r.initial.prior.b.units (sum Line.kept r.entries) r.old ∧
  Balances r.initial.acquired.b.units (sum Line.bought r.entries) r.buyer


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

theorem auction {f r} (h : Supported f r) {route act sold n}
    (a : f.sale.cause=.auction route act sold n) :
    (route.enforcement=true ∨ route.bankruptcy=true) ∧ act=f.sale.move ∧ sold=true ∧
    0<n ∧ n≤(rest f.first).units ∧ r.initial.acquired.b.units=n ∧
    r.initial.prior.b.units=(rest f.first).units-n := by
  have k := h.1.2.2.2.2.2.2.2.1
  simp [External,a,and_assoc] at k
  obtain ⟨_,_,_,_,_,t,u,_,v,j,_⟩ := h.2.1
  rw [a] at t u v j
  have m : count (right f.first f.asset) (.auction route act sold n) = n :=
    Nat.min_eq_right k
  rw [m] at u v j
  exact ⟨t.1,t.2.1,t.2.2,u,k,by rw [j],by rw [v];rfl⟩

theorem decree {f r} (h : Supported f r) {ok ordered p k}
    (a : f.sale.cause=.court ok ordered p k) :
    ok=true ∧ ordered=true ∧ p=f.sale.move.next ∧ k=f.sale.move.key ∧
    0<(rest f.first).units ∧ r.initial.acquired.b.units=(rest f.first).units ∧
    r.initial.prior.b.units=0 := by
  obtain ⟨_,_,_,_,_,t,u,_,v,j,_⟩ := h.2.1
  rw [a] at t u v j
  exact ⟨t.1,t.2.1,t.2.2.1,t.2.2.2,u,by rw [j];rfl,
    by rw [v];exact Nat.sub_self _⟩

def evaluate (f : File) :=
  match f.sale.cause with
  | .auction .. | .court .. => fromAct f
  | _ => Law.evaluate f

theorem unchanged (f) (h : (∃ c, f.sale.cause=.agreement c) ∨
    ∃ named happened who n, f.sale.cause=.statute named happened who n) :
    evaluate f=Law.evaluate f := by
  rcases h with ⟨c,e⟩|⟨_,_,_,_,e⟩ <;> simp [evaluate,e]

theorem evaluate_iff (f r) :
    (∃ ys, evaluate f=some ys ∧ r ∈ ys) ↔ (Allowed f r ∨ Law.Supported f r) ∨ Supported f r := by
  constructor
  · intro h
    unfold evaluate at h
    cases w : f.sale.cause <;> rw [w] at h
    all_goals first | exact Or.inl ((Law.evaluate_iff ..).mp h) | exact Or.inr ((fromAct_iff ..).mp h)
  rintro (old|fresh)
  · have e : evaluate f=Law.evaluate f := by
      apply unchanged
      rcases old with g|g
      · obtain ⟨c,k,_⟩ := g.1.1
        exact Or.inl ⟨_,k⟩
      · obtain ⟨n,k,_⟩ := Law.size g
        exact Or.inr ⟨_,_,_,_,k⟩
    rw [e]
    exact (Law.evaluate_iff ..).mpr old
  · have r := (fromAct_iff ..).mpr fresh
    rcases fresh.1.2.2.2.2.2.2.2.1 with ⟨_,_,_,_,a,_⟩|⟨_,_,_,_,a⟩ <;>
      simpa [evaluate,a] using r
end Dogma.Windup.Portions.Official
