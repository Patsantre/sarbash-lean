import Dogma.CreditorCalls
set_option autoImplicit false
namespace Dogma.Rank.Order.Pool.Terms.Named.Calls

def combinations (d : Text) :=
  (plans d).bind fun x =>
    ((subsets d.base.claims).map (Plan.mk x)).filter (linked d.base)

def Solution (d : Text) (x : Plan) :=
  (Initial d.base x.payment ∧ ∀ c ∈ d.clauses, Accepts Meaning x.payment c) ∧
  link d.base x

theorem space_iff (d x) : x ∈ combinations d ↔ Solution d x := by
  cases x with
  | mk u ks =>
    simp only [combinations,Joint.collect,List.mem_filter,List.mem_map,Plan.mk.injEq,
      subsets_iff,plans_iff,Solution]
    constructor
    · rintro ⟨v,h,⟨ws,m,rfl,rfl⟩,q⟩
      exact ⟨h,(exactly _ ⟨v,ws⟩ h.1.1 m).mp q⟩
    rintro ⟨h,l⟩
    exact ⟨_,h,⟨_,l.1,rfl,rfl⟩,(exactly _ ⟨u,ks⟩ h.1.1 l.1).mpr l⟩

def presented (b : Bond) (x : Plan) := b ∈ x.claims
def present (b : Bond) (x : Plan) := decide (b ∈ x.claims)

theorem present_iff (b x) : present b x = true ↔ presented b x := decide_eq_true_iff _

def ways (p : Pact) := choose (combinations p.money) present p.calls
def examine (p : Pact) (s : Marks) :=
  if authorizedCalls p s then some (ways p) else none

theorem signed_iff (p s xs) :
    examine p s = some xs ↔ Authorized p s ∧ ways p = xs := by
  simp [examine,ite_some_none_eq_some,authorized_iff]

theorem feasible (p s x) :
    (∃ xs, examine p s = some xs ∧ x ∈ xs) ↔
    Authorized p s ∧ Solution p.money x ∧ ∀ c ∈ p.calls, Accepts presented x c := by
  have e : x ∈ ways p ↔ _ := choose_iff (space_iff p.money) present_iff x p.calls
  simp only [signed_iff]
  exact ⟨fun ⟨_,⟨h,rfl⟩,m⟩ => ⟨h,e.mp m⟩,
    fun ⟨h,m⟩ => ⟨_,⟨h,rfl⟩,e.mpr m⟩⟩

theorem impossible (p s) :
    examine p s = some [] ↔
      Authorized p s ∧ ¬Compatible (Solution p.money) presented p.calls := by
  rw [signed_iff]
  have e : (ways p).isEmpty = false ↔ Compatible (Solution p.money) presented p.calls :=
    compatible_iff (space_iff p.money) present_iff p.calls
  rw [← e]
  cases ways p <;> simp [List.isEmpty]

theorem omission (p s) : examine p s = none ↔ ¬Authorized p s := by
  simp [examine,←authorized_iff]

theorem forget {p s xs x} (e : examine p s = some xs) (m : x ∈ xs) :
    (∃ ys, inspect p.money (project p s) = some ys ∧ x.payment ∈ ys) ∧
    (∀ a, a ∈ x.payment.callNow ↔ ∃ b ∈ x.claims, b.creditor = a) ∧
    total x.payment.rows = p.money.base.amount ∧ ∀ z∈x.payment.rows, z.2 ≤ z.1.units := by
  obtain ⟨a,⟨j,l⟩,_⟩ := (feasible ..).mp ⟨xs,e,m⟩
  have h := (possible_iff ..).mpr ⟨a.1,j⟩
  refine ⟨h,l.2,?_⟩
  obtain ⟨_,w,u⟩ := h
  exact conservation w u

theorem requested {p s xs x b} (e : examine p s = some xs) (m : x ∈ xs)
    (q : b ∈ x.claims) : b ∈ p.money.base.claims ∧ b.creditor ∈ x.payment.callNow ∧
      (b.creditor,p) ∈ s ∧ b.creditor ≠ p.money.base.debtor := by
  obtain ⟨a,⟨_,l⟩,_⟩ := (feasible ..).mp ⟨xs,e,m⟩
  have u := l.1.subset q
  exact ⟨u,(l.2 b.creditor).mpr ⟨b,q,rfl⟩,signatures a b u⟩

theorem filtered (f : Person → Bool) (bs : Schedule) :
    Extract (bs.filter fun b => f b.creditor) bs := by
  induction bs with
  | nil => exact Extract.nil
  | cons b bs ih =>
    cases h : f b.creditor
    · simpa [List.filter,h] using Extract.skip b ih
    simpa [List.filter,h] using Extract.take b ih



theorem recover (d s x) :
    (∃ ys, inspect d (project ⟨d,[]⟩ s) = some ys ∧ x ∈ ys) ↔
    ∃ ks xs, examine ⟨d,[]⟩ s = some xs ∧ Plan.mk x ks ∈ xs := by
  constructor
  · intro h
    obtain ⟨a,j,u⟩ := (possible_iff ..).mp h
    obtain ⟨f,g⟩ := j.1.2.2
    refine ⟨_,(feasible ..).mpr ⟨⟨a,by simp⟩,⟨⟨j,u⟩,filtered f d.base.claims,?_⟩,by simp⟩⟩
    intro p
    dsimp only
    rw [←g,selected_iff]
    constructor
    · rintro ⟨k,w⟩
      obtain ⟨b,z,rfl⟩ := List.mem_map.mp k
      exact ⟨b,List.mem_filter.mpr ⟨z,w⟩,rfl⟩
    rintro ⟨b,z,rfl⟩
    obtain ⟨t,w⟩ := List.mem_filter.mp z
    exact ⟨List.mem_map.mpr ⟨b,t,rfl⟩,w⟩
  rintro ⟨_,_,e,m⟩
  exact (forget e m).1

end Dogma.Rank.Order.Pool.Terms.Named.Calls
