import Dogma.CreditorAgreement
set_option autoImplicit false
namespace Dogma.Rank.Order.Pool.Terms.Named



inductive Test where
  | person (a : Atom)
  | right (b : Bond) (lo hi : Nat)
  deriving Repr, DecidableEq

def share (rs : Rows) (b : Bond) := total (rs.filter fun z => z.1 == b)
def check : Test → Behaviour → Bool
  | .person a, x => observe a x
  | .right b lo hi, x => decide (lo ≤ share x.rows b ∧ share x.rows b ≤ hi)

def Meaning : Test → Behaviour → Prop
  | .person a, x => means a x
  | .right b lo hi, x => lo ≤ share x.rows b ∧ share x.rows b ≤ hi

theorem check_iff (a x) : check a x = true ↔ Meaning a x := by
  cases a <;> simp [check,Meaning,observe_iff]

def refers (d : Draft) : Clause Test → Bool
  | .atom (.person a) => (persons (.atom a)).all fun p => decide (p ∈ parties d)
  | .atom (.right b _ _) => decide (b ∈ d.claims)
  | .deny x => refers d x
  | .both x y | .either x y => refers d x && refers d y

def Refers (d : Draft) : Clause Test → Prop
  | .atom (.person a) => ∀ p ∈ persons (.atom a), p ∈ parties d
  | .atom (.right b _ _) => b ∈ d.claims
  | .deny x => Refers d x
  | .both x y | .either x y => Refers d x ∧ Refers d y

theorem refers_iff (d c) : refers d c = true ↔ Refers d c := by
  induction c with
  | atom a => cases a <;> simp [refers,Refers,List.all_eq_true]
  | deny _ ih => exact ih
  | both _ _ ih j | either _ _ ih j => simp only [refers,Refers,Bool.and_eq_true,ih,j]

structure Text where
  base : Draft
  clauses : List (Clause Test)
  deriving Repr, DecidableEq

abbrev Votes := List (Person × Text)
def matching (d : Text) (s : Votes) : Signs :=
  (s.filter fun z => z.2 == d).map fun z => (z.1,d.base)

theorem matching_iff (d s p) : (p,d.base) ∈ matching d s ↔ (p,d) ∈ s := by
  simp only [matching,List.mem_map,List.mem_filter,beq_iff_eq,Prod.mk.injEq,and_true]
  exact ⟨fun ⟨⟨a,b⟩,⟨u,h⟩,m⟩ => by dsimp at h m; subst a b; exact u,
    fun h => ⟨_,⟨h,rfl⟩,rfl⟩⟩

def valid (d : Text) (s : Votes) :=
  authorized d.base (matching d s) && d.clauses.all (refers d.base)

def Signed (d : Text) (s : Votes) :=
  SignedDraft d.base (matching d s) ∧ ∀ c ∈ d.clauses, Refers d.base c

theorem valid_iff (d s) : valid d s = true ↔ Signed d s := by
  simp [valid,Signed,authorized_iff,List.all_eq_true,refers_iff]

theorem voters {d s} (h : Signed d s) :
    ∀ b∈d.base.claims, (b.creditor,d) ∈ s ∧ b.creditor ≠ d.base.debtor := by
  intro b m
  have p := h.1.2.2.2.2.2 b m
  exact ⟨(matching_iff ..).mp p.2.2.1,p.2.1⟩

def Initial (d : Draft) (x : Behaviour) :=
  Space d x ∧ ∀ c ∈ d.conditions, Accepts means x c

def plans (d : Text) :=
  choose (choose (assignments d.base) observe d.base.conditions) check d.clauses

theorem initial_iff (d x) :
    x ∈ choose (assignments d) observe d.conditions ↔ Initial d x :=
  choose_iff (assignments_iff d) observe_iff x d.conditions

theorem plans_iff (d x) : x ∈ plans d ↔
    Initial d.base x ∧ ∀ c ∈ d.clauses, Accepts Meaning x c :=
  choose_iff (initial_iff d.base) check_iff x d.clauses



def inspect (d : Text) (s : Votes) := if valid d s then some (plans d) else none

theorem approved (d s xs) : inspect d s = some xs ↔ Signed d s ∧ plans d = xs := by
  rw [inspect,ite_some_none_eq_some,valid_iff]

theorem possible_iff (d s x) :
    (∃ xs, inspect d s = some xs ∧ x ∈ xs) ↔
    Signed d s ∧ Initial d.base x ∧ ∀ c ∈ d.clauses, Accepts Meaning x c := by
  simp only [approved,plans_iff]
  exact ⟨fun ⟨_,⟨h,rfl⟩,m⟩ => ⟨h,(plans_iff ..).mp m⟩,
    fun ⟨h,m⟩ => ⟨_,⟨h,rfl⟩,(plans_iff ..).mpr m⟩⟩

theorem authorizedButImpossible (d s) : inspect d s = some [] ↔
    Signed d s ∧ ¬ Compatible (Initial d.base) Meaning d.clauses := by
  rw [approved]
  have a : (plans d).isEmpty = false ↔ Compatible (Initial d.base) Meaning d.clauses :=
    compatible_iff (initial_iff d.base) check_iff d.clauses
  rw [←a]
  cases plans d <;> simp [List.isEmpty]

theorem unchanged {d s xs} (h : inspect ⟨d,[]⟩ s = some xs) :
    xs = run d (matching ⟨d,[]⟩ s) := by
  obtain ⟨⟨good,_⟩,rfl⟩ := (approved ..).mp h
  have a : authorized d (matching ⟨d,[]⟩ s) = true := (authorized_iff ..).mpr good
  rw [run,if_pos a]
  change choose (choose (assignments d) observe d.conditions) check [] = _
  generalize choose (assignments d) observe d.conditions = ys
  change choose ys check [] = ys
  induction ys with
  | nil => rfl
  | cons y ys ih => exact congrArg (List.cons y) ih

theorem conservation {d s xs x} (h : inspect d s = some xs) (m : x ∈ xs) :
    total x.rows = d.base.amount ∧ ∀ z∈x.rows, z.2 ≤ z.1.units := by
  obtain ⟨g,p,_⟩ := (possible_iff ..).mp ⟨xs,h,m⟩
  exact preserved d.base (matching d s) x ((run_iff ..).mpr ⟨g.1,p⟩)

end Dogma.Rank.Order.Pool.Terms.Named
