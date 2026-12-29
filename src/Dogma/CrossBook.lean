import Dogma.OffsetConditions





set_option autoImplicit false
namespace Dogma.Offset

structure Bal where
  left : Nat
  counter : Nat
  cash : Nat
  net : Nat
  deriving DecidableEq, Repr

def close (b : Bal) (limit : Nat) :=
  let n := min (min b.left b.counter) limit
  if n = 0 then none else some (Bal.mk (b.left-n) (b.counter-n) b.cash (b.net+n))

def Consumed (x y : Bal) (cap : Nat) :=
  ∃ n, 0 < n ∧ n ≤ cap ∧ y.left+n = x.left ∧ y.counter+n = x.counter ∧
    y.cash = x.cash ∧ y.net = x.net+n ∧ (n = cap ∨ y.left = 0 ∨ y.counter = 0)

theorem consume_iff (x y : Bal) (cap : Nat) : close x cap = some y ↔ Consumed x y cap := by
  simp only [close,Consumed]
  have a := Nat.min_le_left (min x.left x.counter) cap
  have b := Nat.min_le_right (min x.left x.counter) cap
  constructor
  · split
    · intro h; cases h
    · intro h
      cases Option.some.inj h
      refine ⟨min (min x.left x.counter) cap,?_⟩
      simp; omega
  · rintro ⟨n,h,q,p,k,v,u,e⟩
    have hl : min (min x.left x.counter) cap = n := by omega
    simp only [hl,if_neg (Nat.ne_of_gt h)]
    cases y
    simp at *
    omega

def discharge (b : Bal) (n : Nat) :=
  if 0 < n ∧ n ≤ b.left then some (Bal.mk (b.left-n) b.counter (b.cash+n) b.net)
  else none

def Delivered (x y : Bal) (n : Nat) :=
  0 < n ∧ y.left+n = x.left ∧ y.counter = x.counter ∧ y.cash = x.cash+n ∧ y.net = x.net

theorem discharge_iff (x y : Bal) (n : Nat) :
    discharge x n = some y ↔ Delivered x y n := by
  cases y
  unfold discharge Delivered
  split <;> simp <;> omega

structure Assets where
  passive : Claim
  active : Claim
  deriving DecidableEq, Repr

def Assets.start (a : Assets) : Bal := ⟨a.passive.b.units,a.active.b.units,0,0⟩

def shares (a : Assets) (d : Pair) := d.passive == a.passive && d.active == a.active

inductive Step where
  | cash (e : Item Delivery)
  | offset (d : Pair)
  deriving DecidableEq, Repr

def row (v : Reading) : Step → Item Unit
  | .cash e => ⟨e.uid,e.deal,e.time,()⟩
  | .offset d =>
    let k := d.notice.what.received.getD d.notice.time
    ⟨d.notice.uid,d.notice.deal,operative v d k,()⟩

def post (v : Reading) (a : Assets) (t : Moment) (x : Bal) : Step → Option Bal
  | .cash e =>
    if a.passive.b.direct e && e.time.through t then discharge x e.what.units else none
  | .offset d =>
    if shares a d && qualifies v d t then close x d.notice.what.amount else none

def Permitted (v : Reading) (a : Assets) (t : Moment) (x : Bal) (s : Step) (y : Bal) :=
  match s with
  | .cash e => Qualifies a.passive.b e ∧ e.time.through t = true ∧ Delivered x y e.what.units
  | .offset d => d.passive = a.passive ∧ d.active = a.active ∧ Eligible v d t ∧
      Consumed x y d.notice.what.amount

theorem post_iff (v : Reading) (a : Assets) (t : Moment) (x : Bal) (s : Step) (y : Bal) :
    post v a t x s = some y ↔ Permitted v a t x s y := by
  cases s with
  | cash e =>
    simp only [post,Permitted]
    split
    · next h =>
      simp only [Bool.and_eq_true,direct_iff] at h
      simp [h.1,h.2,discharge_iff]
    · next h =>
      simp only [Bool.and_eq_true,direct_iff] at h
      exact ⟨(fun hh => by cases hh),fun ⟨r,k,_⟩ => False.elim (h ⟨r,k⟩)⟩
  | offset d =>
    simp only [post,Permitted]
    split
    · next h =>
      simp only [Bool.and_eq_true,shares,beq_iff_eq,qualifies_iff] at h
      rw [and_iff_right h.1.1,and_iff_right h.1.2,and_iff_right h.2,consume_iff]
    · next h =>
      simp only [Bool.and_eq_true,shares,beq_iff_eq,qualifies_iff] at h
      exact ⟨(fun hh => by cases hh),fun ⟨r,k,b,_⟩ => False.elim (h ⟨⟨r,k⟩,b⟩)⟩

def execute (v : Reading) (a : Assets) (t : Moment) : Bal → List Step → Option Bal
  | x, [] => some x
  | x, s::ss => (post v a t x s).bind (fun y => execute v a t y ss)

inductive Valid (v : Reading) (a : Assets) (t : Moment) : Bal → List Step → Bal → Prop where
  | nil (x) : Valid v a t x [] x
  | cons {x y z s rest} (p : Permitted v a t x s y) (tail : Valid v a t y rest z) :
      Valid v a t x (s::rest) z

theorem execute_iff (v : Reading) (a : Assets) (t : Moment) (x : Bal) (ss : List Step) (z : Bal) :
    execute v a t x ss = some z ↔ Valid v a t x ss z := by
  constructor
  · induction ss generalizing x with
    | nil => intro h; cases Option.some.inj h; exact .nil _
    | cons s ss ih =>
      simp only [execute]
      cases h : post v a t x s with
      | none => simp
      | some y => exact fun k => .cons ((post_iff _ _ _ _ _ _).mp h) (ih _ k)
  · intro h
    induction h with
    | nil => rfl
    | cons p _ ih =>
      rw [execute,(post_iff _ _ _ _ _ _).mpr p]
      exact ih

def run (v : Reading) (a : Assets) (t : Moment) (xs : List Step) :=
  if Trace.ordered (xs.map (row v)) then execute v a t a.start xs else none

theorem run_iff (v : Reading) (a : Assets) (t : Moment) (xs : List Step) (z : Bal) :
    run v a t xs = some z ↔ Trace.Admissible (xs.map (row v)) ∧ Valid v a t a.start xs z := by
  unfold run
  split <;> simp_all [Trace.ordered_iff,execute_iff]

def invariant (a : Assets) (b : Bal) :=
  b.left+b.cash+b.net = a.passive.b.units ∧ b.counter+b.net = a.active.b.units

theorem preserves {v : Reading} {a : Assets} {t : Moment} {x y : Bal} {s : Step}
    (p : Permitted v a t x s y) (h : invariant a x) : invariant a y := by
  unfold invariant at *
  cases s with
  | cash e =>
    obtain ⟨_,_,r⟩ := p
    unfold Delivered at r
    omega
  | offset d =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := p
    omega

theorem conserved {v : Reading} {a : Assets} {t : Moment} {xs : List Step} {z : Bal}
    (h : run v a t xs = some z) : invariant a z := by
  have aux {s : List Step} {b k : Bal} (g : Valid v a t b s k)
      (j : invariant a b) : invariant a k := by
    induction g with
    | nil => exact j
    | cons p _ ih => exact ih (preserves p j)
  exact aux ((run_iff _ _ _ _ _).mp h).2 (by simp [invariant,Assets.start])

theorem no_extra {v : Reading} {a : Assets} {t : Moment} {xs : List Step} {z : Bal}
    (h : run v a t xs = some z) :
    z.net ≤ a.active.b.units ∧ z.cash+z.net ≤ a.passive.b.units := by
  have m := conserved h
  unfold invariant at m
  omega

end Dogma.Offset
