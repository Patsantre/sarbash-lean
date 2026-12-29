import Dogma.RecourseGoods



set_option autoImplicit false

namespace Dogma.Plural.RecourseGoods
open External.Schedule.Expense (duty names othersDue)

inductive Reading where
  | undetermined
  | inKind
  | value (standard : Standard)
  deriving Repr, DecidableEq

structure Measure where
  object : Object
  factor : Nat
  deriving Repr, DecidableEq



def resolve (a : Review) : Reading → Option Measure
  | .undetermined => none
  | .inKind => some ⟨(duty a.r).object,1⟩
  | .value s => a.quote.bind fun q =>
    if q.file == duty a.r && q.atTime == a.r.x.asOf && q.standard == s &&
       q.confirmed == .yes && decide (0 < q.price) then
      some ⟨.money s.currency,q.price⟩
    else none

def Warrant (a : Review) (m : Reading) (v : Measure) :=
  (m = .inKind ∧ v.object = (duty a.r).object ∧ v.factor = 1) ∨
  ∃ s q, m = .value s ∧ a.quote = some q ∧ q.file = duty a.r ∧
    q.atTime = a.r.x.asOf ∧ q.standard = s ∧ q.confirmed = .yes ∧
    0 < q.price ∧ v.object = .money s.currency ∧ v.factor = q.price

theorem resolve_iff (a m v) : resolve a m = some v ↔ Warrant a m v := by
  cases v
  cases m <;> simp [resolve,Warrant,Option.bind_eq_some,ite_some_none_eq_some,and_assoc]
  · exact and_congr eq_comm eq_comm
  apply exists_congr
  intro q
  repeat' apply and_congr Iff.rfl
  exact and_congr eq_comm eq_comm

theorem positive {a m v} (h : Warrant a m v) : 0 < v.factor := by
  rcases h with ⟨_,_,e⟩ | ⟨_,q,_,_,_,_,_,_,p,_,e⟩
  · rw [e]; decide
  rwa [e]




def accepts (a : Review) (o : Object) (e : Passive.Step) : Bool :=
  !e.time.through a.cut ||
  match e.what.act with
  | .paid p k x n =>
    e.deal == (duty a.r).deal && e.what.which == (duty a.r).key &&
    decide (p ∈ othersDue a.r) && k == a.r.payer && x == o && decide (0 < n) &&
    a.r.x.asOf.earlier e.time
  | _ => true

def Returns (a : Review) (o : Object) :=
  ∀ e ∈ a.r.internal, e.time.through a.cut = true →
    ∀ p k x n, e.what.act = .paid p k x n →
      e.deal = (duty a.r).deal ∧ e.what.which = (duty a.r).key ∧
      p ∈ names a.r ∧ p ≠ a.r.payer ∧ k = a.r.payer ∧ x = o ∧
      0 < n ∧ a.r.x.asOf.earlier e.time = true

theorem returns_iff (a o) : a.r.internal.all (accepts a o) = true ↔ Returns a o := by
  rw [List.all_eq_true]
  unfold Returns
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  cases t : e.time.through a.cut <;> cases h : e.what.act <;>
    simp [accepts,t,h,External.Schedule.Expense.othersDue,List.mem_filter,and_assoc]
  exact ⟨fun b _ _ _ _ eq z f g => by subst_vars; exact b,fun b => b _ _ _ _ rfl rfl rfl rfl⟩

def select (a : Review) (m : Reading) : Option Measure :=
  if eligible a then
    (resolve a m).bind fun v =>
      if a.r.internal.all (accepts a v.object) then some v else none
  else none

structure Applies (a : Review) (m : Reading) (v : Measure) : Prop where
  origin : Grounds a
  subject : Warrant a m v
  repayments : Returns a v.object

theorem select_iff (a m v) : select a m = some v ↔ Applies a m v := by
  have e : select a m = some v ↔ Grounds a ∧ Warrant a m v ∧ Returns a v.object := by
    cases h : eligible a <;>
      simp [select,h,← eligible_iff,Option.bind_eq_some,ite_some_none_eq_some,
        returns_iff,resolve_iff,-List.all_eq_true]
  rw [e]
  exact ⟨fun ⟨g,w,r⟩ => ⟨g,w,r⟩,fun h => ⟨h.origin,h.subject,h.repayments⟩⟩


theorem exclusive {a m v w} (h : Applies a m v) (k : Applies a m w) : v = w :=
  Option.some.inj (((select_iff ..).mpr h).symm.trans ((select_iff ..).mpr k))

theorem unspecified (a : Review) :
    select a .undetermined = none ∧
    (∀ p q, portion a p = some q → (∃ k, (duty a.r).object = .thing k) ∧
      q.total = (duty a.r).face ∧ q.count = (names a.r).length) := by
  refine ⟨by simp [select,resolve],?_⟩
  intro p q e
  obtain ⟨g,_,_,h⟩ := (portion_iff ..).mp e
  exact ⟨g.goods,h⟩



theorem distinctObjects {a v w s} (x : Applies a .inKind v) (y : Applies a (.value s) w) :
    v.object ≠ w.object ∧ v.factor = 1 ∧ w.object = .money s.currency := by
  obtain ⟨k,g⟩ := x.origin.goods
  have h := x.subject
  have b := y.subject
  unfold Warrant at h b
  rcases h with ⟨_,r,f⟩|⟨_,_,e,_⟩
  · rcases b with ⟨e,_⟩|⟨_,_,e,_,_,_,_,_,_,p,_⟩
    · contradiction
    cases e
    exact ⟨by simp [r,g,p],f,p⟩
  contradiction



theorem noSwitch {a m n v w e p k x amount}
    (h : Applies a m v) (g : Applies a n w)
    (i : e ∈ a.r.internal) (t : e.time.through a.cut = true)
    (paid : e.what.act = .paid p k x amount) : m = n ∧ v = w := by
  have same : v.object = w.object :=
    (h.repayments e i t _ _ _ _ paid).2.2.2.2.2.1.symm.trans
      (g.repayments e i t _ _ _ _ paid).2.2.2.2.2.1
  have eq : m = n := by
    rcases h.subject with ⟨rfl,_⟩|⟨s,q,rfl,q₁,_,_,s₁,_⟩ <;>
      rcases g.subject with ⟨rfl,_⟩|⟨u,j,rfl,q₂,_,_,s₂,_⟩
    · rfl
    · exact ((distinctObjects h g).1 same).elim
    · exact ((distinctObjects g h).1 same.symm).elim
    obtain rfl := Option.some.inj (q₁.symm.trans q₂)
    rw [← s₁,← s₂]
  subst n
  exact ⟨rfl,exclusive h g⟩


theorem singleReceipt {a m v} (h : Applies a m v) {e u : Passive.Step}
    {p k x n j l y b} (i : e ∈ a.r.internal) (r : u ∈ a.r.internal)
    (t : e.time.through a.cut = true) (id : e.uid = u.uid)
    (f : e.what.act = .paid p k x n) (g : u.what.act = .paid j l y b) :
    e = u ∧ p = j ∧ k = l ∧ x = y ∧ n = b ∧ e.uid ∉ External.ids (now a).x ∧
    p ∈ names a.r ∧ p ≠ a.r.payer ∧ k = a.r.payer ∧ x = v.object ∧
    0 < n ∧ a.r.x.asOf.earlier e.time = true := by
  obtain rfl := Trace.unique_id h.origin.ordered i r id
  cases f.symm.trans g
  exact ⟨rfl,rfl,rfl,rfl,rfl,(h.origin.separate _ i t).1,
    (h.repayments _ i t _ _ _ _ f).2.2⟩

end Dogma.Plural.RecourseGoods
