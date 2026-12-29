import Dogma.ContractCost
import Dogma.SuretyContract



set_option autoImplicit false
namespace Dogma.Costs.Point

inductive Kind where | transport | material | other (i : Key)
  deriving Repr, DecidableEq
structure Expense where
  debt : Bond
  kind : Kind
  sum : Nat
  deriving Repr, DecidableEq
structure Direction where
  debt : Bond
  kind : Kind
  charge : Allocation
  deriving Repr, DecidableEq
abbrev Record := List Direction
def found (e : Expense) (xs : Record) :=
  (xs.filter (fun x => x.debt==e.debt && x.kind==e.kind)).map Direction.charge
theorem localSource (e xs a) :
    a ∈ found e xs ↔ (⟨e.debt,e.kind,a⟩ : Direction) ∈ xs := by
  simp only [found,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq]
  exact ⟨fun ⟨⟨d,k,p⟩,⟨u,v,w⟩,r⟩ => by dsimp at v w r; subst d k p; exact u,
    fun h => ⟨_,⟨h,rfl,rfl⟩,rfl⟩⟩

structure Answer where
  payer : Person
  sum : Nat
  why : List Allocation
  deriving Repr, DecidableEq

def one (e : Expense) (xs : Record) :=
  let rs := found e xs
  ((choices e.debt rs).filter fun p => rs.all (fun a => a.person==p)).map
    fun p => Answer.mk p e.sum rs
def Grounds (e : Expense) (xs : Record) (p : Person) :=
  ((¬∃ a, (⟨e.debt,e.kind,a⟩ : Direction) ∈ xs) ∧ p=e.debt.debtor ∨
    ∃ a, (⟨e.debt,e.kind,a⟩ : Direction) ∈ xs ∧ a.person=p) ∧
  ∀ a, (⟨e.debt,e.kind,a⟩ : Direction) ∈ xs → a.person=p

theorem gap (e xs) :
    found e xs=[] ↔ ¬∃ a, (⟨e.debt,e.kind,a⟩ : Direction) ∈ xs := by
  simp only [←localSource]
  cases found e xs <;> simp
  rename_i x _
  exact ⟨x,fun h => False.elim (h rfl)⟩
theorem assigns (e xs z) :
    z ∈ one e xs ↔ Grounds e xs z.payer ∧ z.sum=e.sum ∧ z.why=found e xs := by
  simp only [one,List.mem_map,List.mem_filter,List.all_eq_true,choice_iff,
    gap,localSource,Grounds,beq_iff_eq]
  constructor
  · rintro ⟨p,g,rfl⟩; exact ⟨g,rfl,rfl⟩
  · rintro ⟨u,j,k⟩
    refine ⟨z.payer,u,?_⟩
    cases z
    simp_all
theorem unique (e xs x y) (hx : x ∈ one e xs) (hy : y ∈ one e xs) : x=y := by
  obtain ⟨⟨h,u⟩,m,r⟩ := (assigns ..).mp hx
  obtain ⟨⟨k,v⟩,n,s⟩ := (assigns ..).mp hy
  have same : x.payer=y.payer := by
    rcases h with ⟨g,a⟩|⟨b,l,o⟩
    · rcases k with ⟨_,c⟩|⟨d,f,_⟩
      · exact a.trans c.symm
      · exact False.elim (g ⟨d,f⟩)
    · exact o.symm.trans (v b l)
  cases x; cases y
  simp_all

def single (e : Expense) (xs : Record) := (one e xs).head?.toList
theorem selected (e xs z) : z ∈ single e xs ↔ z ∈ one e xs := by
  have h := unique e xs
  unfold single
  cases eq : one e xs with
  | nil => simp
  | cons x l =>
    rw [eq] at h
    have oneElem : z ∈ [x] ↔ z=x := by simp
    change z ∈ [x] ↔ z ∈ x::l
    rw [oneElem]
    exact ⟨fun k => k.symm ▸ List.mem_cons_self _ _,fun k => h z x k (List.mem_cons_self _ _)⟩

def options (e : Expense) (versions : Option (List Record)) :=
  versions.map (fun xss => xss.bind (single e))
theorem versions (e vs z) :
    (∃ ys, options e vs=some ys ∧ z ∈ ys) ↔
    ∃ xss, vs=some xss ∧ ∃ xs ∈ xss,
      Grounds e xs z.payer ∧ z.sum=e.sum ∧ z.why=found e xs := by
  cases vs <;> simp [options,Joint.collect,selected,assigns]

end Dogma.Costs.Point
