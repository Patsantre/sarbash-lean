import Dogma.NamedRows
import Dogma.FarmCases
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Plural.Choice

inductive Rule where
  | equal | named (rows : Table) | incomplete | inconsistent
  deriving Repr, DecidableEq



inductive Record where
  | noException
  | known (change : Agreement)
  | disputed (change : Agreement)
  | openText
  | conflict
  deriving Repr, DecidableEq

def byPerson (f : File) (s : SideKind) (xs : Table) :=
  match Named.arrange (f.side s).ids xs with
  | none => Rule.inconsistent
  | some ys => if divided f s ys then Rule.named ys else Rule.inconsistent

theorem names_iff (f s xs ys) :
    byPerson f s xs=.named ys ↔ Named.Same (f.side s).ids xs ys ∧ Division f s ys := by
  rw [←Named.arrange_iff,←divided_iff]
  cases h : Named.arrange (f.side s).ids xs with
  | none => simp [byPerson,h]
  | some z =>
    cases e : divided f s z <;> simp [byPerson,h,e] <;>
      intro k <;> subst ys <;> exact e

def one (v : Reading) (f : File) (s : SideKind) (a : Agreement) :=
  if counts v f s a then byPerson f s a.contents else .equal

def rules (v : Reading) (f : File) (s : SideKind) : Record → List Rule
  | .noException => [.equal]
  | .known a => [one v f s a]
  | .disputed a => [.equal,one v f s {a with established:=true}]
  | .openText => [.incomplete]
  | .conflict => [.inconsistent]

theorem noOrder (v f s) (a : Agreement) (xs ys : Table)
    (hx : Many.Distinct (xs.map Prod.fst)) (hy : Many.Distinct (ys.map Prod.fst))
    (same : ∀ r, r ∈ xs ↔ r ∈ ys) :
    one v f s {a with contents:=xs}=one v f s {a with contents:=ys} := by
  simp [one,counts,byPerson,Named.unchanged (f.side s).ids xs ys hx hy same]

theorem exception_iff (v f s a ys) :
    one v f s a=.named ys ↔ counts v f s a=true ∧
      Named.Same (f.side s).ids a.contents ys ∧ Division f s ys := by
  cases e : counts v f s a <;> simp [one,e,names_iff]

def entitlement (f : File) (s : SideKind) (p : Person) : Rule → Option Ratio
  | .equal => defaultPart f s p
  | .named ys => (amount f s (some ys) p).map (fun n => Ratio.mk n 1)
  | _ => none

def display (v f s p d) :=
  (rules v f s d).map (fun e => (e,entitlement f s p e))

theorem choices (v f s p d r z) :
    (r,z) ∈ display v f s p d ↔ r ∈ rules v f s d ∧ entitlement f s p r=z := by
  simp [display,List.mem_map]
  exact ⟨fun ⟨_,h,rfl,e⟩ => ⟨h,e⟩,fun ⟨h,e⟩ => ⟨_,h,rfl,e⟩⟩

theorem special_iff (v f s p a ys n) :
    (.named ys,some ⟨n,1⟩) ∈ display v f s p (.known a) ↔
    counts v f s a=true ∧ Named.Same (f.side s).ids a.contents ys ∧
    Division f s ys ∧ (p,n) ∈ ys := by
  rw [choices]
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false,eq_comm (a:=Rule.named ys),exception_iff,
    entitlement,Option.map_eq_some',amount_iff,Ratio.mk.injEq,and_true]
  constructor
  · rintro ⟨⟨k,j,g⟩,q,⟨zs,l,h⟩,rfl⟩
    obtain ⟨_,m|⟨m,_⟩⟩ := l
    · cases m; exact ⟨k,j,g,h⟩
    contradiction
  rintro ⟨k,j,g,h⟩
  exact ⟨⟨k,j,g⟩,_,⟨_,⟨g,.inl rfl⟩,h⟩,rfl⟩

theorem pending (v f s p a r z) :
    (r,z) ∈ display v f s p (.disputed a) ↔
      (r=.equal ∧ z=defaultPart f s p) ∨
      (r,z) ∈ display v f s p (.known {a with established:=true}) := by
  simp only [choices,rules,List.mem_cons,List.not_mem_nil,or_false,or_and_right]
  exact or_congr (by constructor <;> rintro ⟨rfl,e⟩ <;> exact ⟨rfl,e.symm⟩) Iff.rfl

theorem fractional (v f s p q) :
    (.equal,some q) ∈ display v f s p .noException ↔
      Frame f ∧ p ∈ (f.side s).ids ∧ q.total=f.face ∧ q.count=(f.side s).ids.length := by
  simp [choices,rules,entitlement,default_iff]

end Dogma.Plural.Choice
