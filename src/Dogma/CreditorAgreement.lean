import Dogma.CreditorSchedules
set_option autoImplicit false
namespace Dogma.Rank.Order.Pool.Terms


structure Behaviour where
  rows : Rows
  callNow : List Person
  deriving Repr, DecidableEq

inductive Atom where
  | calls (p : Person)
  | band (p : Person) (lo hi : Nat)
  deriving Repr, DecidableEq

def portion (rs : Rows) (p : Person) :=
  total (rs.filter fun x => x.1.creditor==p)

def observe : Atom → Behaviour → Bool
  | .calls p, x => decide (p ∈ x.callNow)
  | .band p lo hi, x => decide (lo ≤ portion x.rows p ∧ portion x.rows p ≤ hi)

def means : Atom → Behaviour → Prop
  | .calls p, x => p ∈ x.callNow
  | .band p lo hi, x => lo ≤ portion x.rows p ∧ portion x.rows p ≤ hi

theorem observe_iff (a x) : observe a x=true ↔ means a x := by
  cases a <;> simp [observe,means]

def persons : Clause Atom → List Person
  | .atom (.calls p) | .atom (.band p _ _) => [p]
  | .deny a => persons a
  | .both a b | .either a b => persons a ++ persons b

structure Draft where
  serial : Key
  debtor : Person
  unit : Key
  amount : Nat
  queue : Bool
  claims : Schedule
  conditions : List (Clause Atom)
  deriving Repr, DecidableEq

abbrev Signs := List (Person × Draft)
def parties (d : Draft) := d.claims.map Bond.creditor

def evidence (d : Draft) (s : Signs) : Signatures :=
  (s.filter fun z => z.2==d).map fun z => (z.1,d.claims)

theorem signed (d s p) : (p,d.claims) ∈ evidence d s ↔ (p,d) ∈ s := by
  simp only [evidence,List.mem_map,List.mem_filter,beq_iff_eq,Prod.mk.injEq,and_true]
  exact ⟨fun ⟨⟨a,b⟩,⟨u,h⟩,m⟩ => by dsimp at h m; subst a b; exact u,
    fun h => ⟨_,⟨h,rfl⟩,rfl⟩⟩

def authorized (d : Draft) (s : Signs) :=
  (d.conditions.all fun c => (persons c).all fun p => decide (p ∈ parties d)) &&
    decide (0 < d.amount) && (d.claims.all fun b =>
      b.conduct==.doAct && b.object==.money d.unit && decide (0 < b.units)) &&
    agreed .alike d.debtor d.claims (evidence d s)

def SignedDraft (d : Draft) (s : Signs) :=
  (∀ c ∈ d.conditions, ∀ p ∈ persons c, p ∈ parties d) ∧
  0 < d.amount ∧
  (∀ b ∈ d.claims, b.conduct=.doAct ∧ b.object=.money d.unit ∧ 0<b.units) ∧
  Stable d.claims ∧
  (∃ x ∈ d.claims, ∃ y ∈ d.claims, x.creditor ≠ y.creditor) ∧
  ∀ b ∈ d.claims, b.debtor=d.debtor ∧ b.creditor≠d.debtor ∧ (b.creditor,d) ∈ s ∧
    ∀ y ∈ d.claims, b.object=y.object

theorem authorized_iff (d s) : authorized d s=true ↔ SignedDraft d s := by
  simp [authorized,SignedDraft,agreed_iff,Collective,signed,List.all_eq_true,and_assoc]

def assignments (d : Draft) :=
  (allocate d.queue d.amount d.claims).bind fun rs =>
    (requests (parties d)).map fun ks => Behaviour.mk rs ks

def Space (d : Draft) (x : Behaviour) :=
  x.rows.map Prod.fst=d.claims ∧ SplitOf d.queue d.amount x.rows ∧
    ∃ f, selected f (parties d) = x.callNow

theorem assignments_iff (d x) : x ∈ assignments d ↔ Space d x := by
  cases x
  simp only [assignments,Joint.collect,List.mem_map,allocate_iff,requests_iff,
    Behaviour.mk.injEq,Space]
  exact ⟨fun ⟨_,⟨h,g⟩,_,k,rfl,rfl⟩ => ⟨h,g,k⟩,
    fun ⟨h,g,k⟩ => ⟨_,⟨h,g⟩,_,k,rfl,rfl⟩⟩

def run (d : Draft) (s : Signs) :=
  if authorized d s then choose (assignments d) observe d.conditions else []

theorem run_iff (d s x) : x ∈ run d s ↔
    SignedDraft d s ∧ Space d x ∧ ∀ c ∈ d.conditions, Accepts means x c := by
  rw [run,←authorized_iff]
  split <;> rename_i h <;> simp only [h,not_false_eq_true,not_true_eq_false,
    and_self,true_and,false_and,List.not_mem_nil,choose_iff (assignments_iff d) observe_iff]

theorem possible (d s) : (run d s).isEmpty=false ↔
    SignedDraft d s ∧ Compatible (Space d) means d.conditions := by
  rw [run,←authorized_iff]
  split
  · rename_i h
    simp [h,compatible_iff (assignments_iff d) observe_iff]
  · rename_i h
    simp [h,List.isEmpty]

theorem preserved (d s x) (h : x ∈ run d s) :
    total x.rows=d.amount ∧ ∀ z ∈ x.rows, z.2≤z.1.units := by
  exact conserved d.queue _ _ ((Pool.exact ..).mpr ((run_iff ..).mp h).2.1.2.1)

theorem only_creditors (d s x) (h : x ∈ run d s) (p : Person)
    (k : p ∈ x.callNow ∨ ∃ c ∈ d.conditions, p ∈ persons c) :
    p ∈ parties d ∧ p ≠ d.debtor ∧ (p,d) ∈ s := by
  obtain ⟨ok,⟨_,_,f,rfl'⟩,_⟩ := (run_iff ..).mp h
  have m : p ∈ parties d := by
    rcases k with called|⟨c,u,v⟩
    · rw [←rfl'] at called
      exact ((selected_iff ..).mp called).1
    exact ok.1 c u p v
  refine ⟨m,?_⟩
  obtain ⟨b,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,a,e,_⟩ := ok.2.2.2.2.2 b j
  exact ⟨a,e⟩

def projection (d : Draft) (x : Behaviour) : Proposal :=
  ⟨d.serial,d.debtor,d.unit,d.amount,x.rows,d.queue⟩



theorem old_iff (d s x) (h : x ∈ run d s) (m : Marks) :
    accepted (projection d x) m=true ↔
      ∀ b ∈ d.claims, (b.creditor,projection d x) ∈ m := by
  obtain ⟨⟨_,a,k,t,z,w⟩,⟨eq,sp,_⟩,_⟩ := (run_iff ..).mp h
  have matchClaims : claims (projection d x)=d.claims := eq
  rw [Pool.consent,matchClaims]
  constructor
  · rintro ⟨_,_,_,_,_,u⟩ b j
    exact (u b j).2.2.1
  intro signs
  refine ⟨a,k,sp,t,z,?_⟩
  intro b j
  obtain ⟨f,g,_,u⟩ := w b j
  exact ⟨f,g,signs b j,u⟩

end Dogma.Rank.Order.Pool.Terms
