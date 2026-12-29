import Dogma.DeviationBasis



set_option autoImplicit false
namespace Dogma.Exchange.DeviationBasis

inductive Force where | binding | waivable
  deriving Repr, DecidableEq



structure Version where
  attachment : Attachment
  refusal : Force
  suspension : Force
  damages : Force
  seller : Force
  buyer : Force
  deriving Repr, DecidableEq

def Version.force (v : Version) : Head → Force
  | .measure .abandon => v.refusal
  | .measure .suspend => v.suspension
  | .loss => v.damages
  | .court .seller => v.seller
  | .court .buyer => v.buyer

def uniform (a : Attachment) (f : Force) : Version := ⟨a,f,f,f,f,f⟩



def alternatives (a : Attachment) (e : Evidence) :=
  e.options.map fun b => uniform a (if b then .binding else .waivable)

theorem alternatives_iff (a e v) :
    v ∈ alternatives a e ↔
      (e.allows true = true ∧ v = uniform a .binding) ∨
      (e.allows false = true ∧ v = uniform a .waivable) := by
  simp only [alternatives,List.mem_map,Evidence.option_iff]
  constructor
  · rintro ⟨b,h,rfl⟩
    cases b
    · exact .inr ⟨h,rfl⟩
    · exact .inl ⟨h,rfl⟩
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
    · exact ⟨true,h,rfl⟩
    · exact ⟨false,h,rfl⟩

inductive Ground (α : Type) where
  | ordinary
  | statute (law : α)
  | contract (clause : α)
  | joint (force : Force) (law clause : α)
  deriving Repr, DecidableEq

variable {α : Type}


def choose (k : Force) : Finding α → Finding α → Option (Ground α)
  | .absent, .absent => some .ordinary
  | .found x, .absent => some (.statute x)
  | .absent, .found y => some (.contract y)
  | .found x, .found y => some (.joint k x y)
  | _, _ => none

def Ground.law : Ground α → Finding α
  | .ordinary | .contract _ => .absent
  | .statute x | .joint _ x _ => .found x

def Ground.deal : Ground α → Finding α
  | .ordinary | .statute _ => .absent
  | .contract y | .joint _ _ y => .found y

def Ground.compatible (k : Force) : Ground α → Prop
  | .joint f _ _ => k = f
  | _ => True

theorem choose_iff (k l c) (g : Ground α) :
    choose k l c = some g ↔ l = g.law ∧ c = g.deal ∧ g.compatible k := by
  cases g <;> cases l <;> cases c <;>
    simp [choose,Ground.law,Ground.deal,Ground.compatible,and_assoc,and_left_comm,and_comm]

theorem blocked_iff (k) (l c : Finding α) :
    choose k l c = none ↔
      l = .gap ∨ l = .conflict ∨ c = .gap ∨ c = .conflict := by
  cases l <;> cases c <;> simp [choose]



structure File where
  rows : Register
  versions : List (Point × Version)
  deriving Repr, DecidableEq

def basis [DecidableEq α] (d : File) (p : Point) (v : Version) (q : Question α) :=
  choose (v.force q.head) (inspect p .statute d.rows q) (inspect p .contract d.rows q)

def Based (d : File) (p : Point) (v : Version) (q : Question α) (g : Ground α) :=
  ReadingOf p .statute d.rows q g.law ∧ ReadingOf p .contract d.rows q g.deal ∧
  g.compatible (v.force q.head)

theorem basis_iff [DecidableEq α] (d p v) (q : Question α) (g : Ground α) :
    basis d p v q = some g ↔ Based d p v q g := by
  simp only [basis,choose_iff,inspect_iff,Based]

theorem ordinary_iff [DecidableEq α] (d p v) (q : Question α) :
    basis d p v q = some .ordinary ↔
      ∀ s, Complete p s d.rows q ∧ ¬ ∃ x, States p s d.rows q x := by
  rw [basis_iff]
  constructor
  · intro b s
    cases s
    · exact b.1
    · exact b.2.1
  · intro h
    exact ⟨h .statute,h .contract,trivial⟩

def branches (d : File) (p : Point) :=
  (d.versions.filter fun i => i.1 == p).map Prod.snd

theorem branches_iff (d p v) : v ∈ branches d p ↔ (p,v) ∈ d.versions := by
  simp only [branches,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨x,y⟩,⟨i,h⟩,e⟩
    change x = p at h
    change y = v at e
    exact h ▸ e ▸ i
  · exact fun i => ⟨(p,v),⟨i,rfl⟩,rfl⟩


def run {β : Type} (d : File) (p : Point) (eval : Version → β) :=
  (branches d p).map fun v => (v,eval v)

theorem run_iff {β : Type} (d p) (eval : Version → β) (v b) :
    (v,b) ∈ run d p eval ↔ (p,v) ∈ d.versions ∧ eval v = b := by
  simp only [run,List.mem_map,branches_iff,Prod.mk.injEq]
  exact ⟨fun ⟨_,h,rfl,k⟩ => ⟨h,k⟩,fun ⟨h,k⟩ => ⟨v,h,rfl,k⟩⟩

theorem sameVersion [DecidableEq α] {β : Type} [DecidableEq β]
    (d p) (q : Question α) (w : Question β) (v g h) :
    (v,some g,some h) ∈ run d p (fun u => (basis d p u q,basis d p u w)) ↔
      (p,v) ∈ d.versions ∧ Based d p v q g ∧ Based d p v w h := by
  simp only [run_iff,Prod.mk.injEq,basis_iff]


def enact (usual : α) : Ground α → α
  | .ordinary => usual
  | .statute x | .joint .binding x _ => x
  | .contract y | .joint .waivable _ y => y



def limits : Ground Scale → Limits
  | .ordinary => {}
  | .statute (.capAt m) | .contract (.capAt m)
  | .joint .waivable _ (.capAt m) => {mandatory := some m}
  | .statute (.replace n) | .contract (.replace n)
  | .joint .waivable _ (.replace n)
  | .joint .binding (.replace n) _ => {agreed := some n}
  | .joint .binding (.capAt m) (.capAt k) => {mandatory := some (min m k)}
  | .joint .binding (.capAt m) (.replace n) => ⟨some m,some n⟩

def Within (usual n : Nat) : Scale → Prop
  | .capAt m => n ≤ usual ∧ n ≤ m
  | .replace k => n ≤ k

def Extent (usual n : Nat) : Ground Scale → Prop
  | .ordinary => n ≤ usual
  | .statute x | .contract x | .joint .waivable _ x => Within usual n x
  | .joint .binding (.replace m) _ => n ≤ m
  | .joint .binding (.capAt m) y => n ≤ m ∧ Within usual n y

theorem extent_iff (g usual n) :
    n ≤ ceiling (limits g) usual ↔ Extent usual n g := by
  cases g with
  | ordinary => simp [limits,Extent,ceiling]
  | statute x | contract x => cases x <;> simp [limits,Extent,Within,ceiling,Nat.le_min,and_comm]
  | joint f x y =>
    cases f <;> cases x <;> cases y <;>
      simp [limits,Extent,Within,ceiling,Nat.le_min,and_assoc,and_left_comm,and_comm]

end Dogma.Exchange.DeviationBasis
