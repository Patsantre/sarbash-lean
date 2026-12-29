import Dogma.EventKeys
import Dogma.RequiredConduct
import Dogma.GoodFaith





set_option autoImplicit false
namespace Dogma.SingleConform.TwoSides
open Standard Standard.Conform

inductive Role where | debtor | creditor deriving Repr, DecidableEq
inductive Origin where | condition | performanceRule deriving Repr, DecidableEq

def party (b : Bond) (r : Role) :=
  match r with | .debtor => b.debtor | .creditor => b.creditor

structure Test (α : Type) where
  role : Role
  origin : Origin
  key : Key
  view : α → Evidence

variable {α : Type}

def source : Origin → Standard.Source
  | .condition => .term
  | .performanceRule => .law

def item (t : Test α) : Question α :=
  ⟨.named,fun | .obligation => .resolved ⟨309,0⟩ | _ => .missing,false,
    fun _ _ => [⟨source t.origin,fun a => t.view a == .yes⟩]⟩

theorem one (v t) (a : α) : Met v (item t) a ↔ t.view a = .yes := by
  have h : Met v (item t) a ↔
      Fits v [⟨source t.origin,fun x => t.view x == .yes⟩] a :=
    ⟨fun ⟨_,_,_,p⟩ => p, fun p => ⟨.obligation,⟨309,0⟩,rfl,p⟩⟩
  rw [h,← Conform.exact]
  cases t.origin <;>
    simp [accepts,main,source,Source.primary,List.isEmpty,List.filter,allMatch,List.all]

def For (ts : List (Test α)) (r : Role) (a : α) :=
  ∀ t ∈ ts, t.role = r → t.view a = .yes

def Together (ts : List (Test α)) (a : α) :=
  For ts .debtor a ∧ For ts .creditor a

def represented (ts : List (Test α)) (r : Role) := ts.any fun t => t.role == r
def full (b : Bond) (ts : List (Test α)) :=
  b.debtor != b.creditor && represented ts .debtor && represented ts .creditor &&
  EventKeys.distinct (ts.map Test.key)

theorem roster (b ts) :
    full (α := α) b ts = true ↔ b.debtor ≠ b.creditor ∧
      (∀ r, ∃ t ∈ ts, t.role = r) ∧ EventKeys.Unique (ts.map Test.key) := by
  simp only [full,Bool.and_eq_true,represented,List.any_eq_true,beq_iff_eq,
    bne_iff_ne,EventKeys.distinct_iff]
  constructor
  · rintro ⟨⟨⟨n,d⟩,c⟩,u⟩
    exact ⟨n,fun | .debtor => d | .creditor => c,u⟩
  · rintro ⟨n,g,u⟩; exact ⟨⟨⟨n,g _⟩,g _⟩,u⟩

theorem both (ts) (a : α) : Together ts a ↔ ∀ t ∈ ts, t.view a = .yes := by
  constructor
  · intro s t j
    cases e : t.role with
    | debtor => exact s.1 t j e
    | creditor => exact s.2 t j e
  · exact fun h => ⟨fun t m _ => h t m,fun t m _ => h t m⟩

theorem same (v b ts) (a : α) (h : full b ts = true) :
    Meets v (ts.map item) a ↔ Together ts a := by
  obtain ⟨t,j,_⟩ := ((roster ..).mp h).2.1 .debtor
  rw [both]
  constructor
  · intro x q k
    exact (one ..).mp (x.2 _ (List.mem_map.mpr ⟨q,k,rfl⟩))
  · intro y
    refine ⟨⟨_,List.mem_map.mpr ⟨t,j,rfl⟩⟩,?_⟩
    intro q m
    obtain ⟨z,k,rfl⟩ := List.mem_map.mp m
    exact (one ..).mpr (y z k)

def mandate (b : Bond) (ts : List (Test α)) (witness : α) :=
  full b ts && ts.all (fun q => q.view witness == .yes)

theorem mandate_iff (b ts) (a : α) :
    mandate b ts a = true ↔ full b ts = true ∧ Together ts a := by
  simp [mandate,both,List.all_eq_true]

theorem each_party (v b ts) (a : α) (h : mandate b ts a = true) (r : Role) :
    Instruction.Required v (ts.map item) (For ts r) ∧
    ∃ t ∈ ts, t.role = r ∧ Instruction.Required v (ts.map item) (Met v (item t)) := by
  obtain ⟨f,w⟩ := (mandate_iff ..).mp h
  have possible := (same v _ _ _ f).mpr w
  obtain ⟨t,j,m⟩ := ((roster ..).mp f).2.1 r
  refine ⟨⟨⟨a,possible⟩,?_⟩,t,j,m,Instruction.rule
    (List.mem_map.mpr ⟨t,j,rfl⟩) ⟨a,possible⟩⟩
  intro y ok q k _
  exact (both ..).mp ((same v _ _ _ f).mp ok) q k

theorem possible (v b ts) (f : full (α := α) b ts = true) :
    (∃ x, mandate b ts x = true) ↔
    (∀ r, Instruction.Required v (ts.map item) (For ts r)) := by
  constructor
  · exact fun ⟨a,h⟩ r => (each_party v b ts a h r).1
  · intro g
    obtain ⟨a,w⟩ := (g .debtor).1
    exact ⟨a,(mandate_iff ..).mpr ⟨f,(same v b ts a f).mp w⟩⟩

def failures (b : Bond) (ts : List (Test α)) (a : α) :=
  (ts.filter (fun t => t.view a == .no)).map fun q => (party b q.role,q.key,q.origin)

theorem target (b ts) (a : α) (p k o) :
    (p,k,o) ∈ failures b ts a ↔
      ∃ t ∈ ts, t.view a = .no ∧ party b t.role = p ∧ t.key = k ∧ t.origin = o := by
  simp [failures,List.mem_map,List.mem_filter,and_assoc]

theorem excludes (v b ts) (a w : α) (ok : mandate b ts w = true) (p k o)
    (bad : (p,k,o) ∈ failures b ts a) :
    Instruction.Required v (ts.map item) (fun x => x ≠ a) := by
  obtain ⟨t,j,f,_⟩ := (target ..).mp bad
  have r := (each_party v b ts w ok t.role).1
  refine ⟨r.1,?_⟩
  rintro _ h rfl
  rw [r.2 _ h t j rfl] at f
  contradiction

def parties (b : Bond) : Faith.Participation := ⟨b.deal,b.debtor,b.creditor,.obligation⟩
theorem faith_owed (b ts) (a : α) (ok : mandate b ts a = true) (v s r) :
    Faith.duty (parties b) v .performing (party b r)
      (party b (match r with | .debtor => .creditor | .creditor => .debtor)) s = true := by
  have n := ((roster ..).mp ((mandate_iff ..).mp ok).1).1
  cases r <;> simp [Faith.duty_iff,Faith.Counterparts,Faith.Covered,parties,party,n]
end Dogma.SingleConform.TwoSides
