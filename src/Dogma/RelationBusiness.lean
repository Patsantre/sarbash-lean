import Dogma.JointQuestions



set_option autoImplicit false
namespace Dogma.Plural.JointDuty.Linkage

inductive Test where | citation | wholeSide | twoActors
  deriving DecidableEq, Repr

structure Input where
  debt : File
  connection : Evidence := .unknown

  actors : List Person := []
  contracts : List Clause := []
  byLaw : List SideKind := []
  undivided : Bool := false
  payException : Evidence := .no
  claimException : Evidence := .no
  deriving DecidableEq, Repr

def part (a : Input) (s : SideKind) (v : Test) (c : Bool) :=
  let ids := (a.debt.side s).ids
  match v with
  | .citation => c
  | .wholeSide => business .members a.debt s a.actors
  | .twoActors => ids.any (fun p => decide (p ∈ a.actors) &&
      ids.any (fun q => p != q && decide (q ∈ a.actors)))

def Relates (a : Input) (s : SideKind) (v : Test) (c : Bool) :=
  match v with
  | .citation => c = true
  | .wholeSide => ∀ p ∈ (a.debt.side s).ids, p ∈ a.actors
  | .twoActors => ∃ p ∈ (a.debt.side s).ids, p ∈ a.actors ∧
      ∃ q ∈ (a.debt.side s).ids, p ≠ q ∧ q ∈ a.actors

theorem part_iff (a s v c) : part a s v c = true ↔ Relates a s v c := by
  cases v
  · exact Iff.rfl
  · exact (scope _ _ _).2
  · simp [part,Relates,List.any_eq_true,and_assoc]

def why (a : Input) (s : SideKind) (v : Test) (c removed : Bool) : Reasons :=
  {statutory:=decide (s ∈ a.byLaw), agreed:=binds a.debt s a.contracts,
   indivisible:=a.undivided, enterprise:=part a s v c, displaced:=removed}

def Grounded (a : Input) (s : SideKind) (v : Test) (c removed : Bool) :=
  Frame a.debt ∧ (∃ p ∈ (a.debt.side s).ids, ∃ q ∈ (a.debt.side s).ids, p ≠ q) ∧
  (s ∈ a.byLaw ∨
    (∃ x ∈ a.contracts, x.deal = a.debt.deal ∧ a.debt.key ∈ x.debts ∧
      x.side = s ∧ x.accepted = true) ∨
    a.undivided = true ∨ (Relates a s v c ∧ removed = false))

theorem grounds (a : Input) (s v c r) :
    determined a.debt s (why a s v c r) = true ↔ Grounded a s v c r := by
  simp [determined_iff,Grounded,Supported,why,binds_iff,part_iff]

def results (a : Input) (v : Test) :=
  a.connection.options.bind fun c => a.payException.options.bind fun u =>
    a.claimException.options.map fun w =>
      (determined a.debt .payers (why a .payers v c u),
       determined a.debt .holders (why a .holders v c w))

def Matches (b : Bool) (p : Prop) := (b = true ↔ p)

theorem joint (a v x y) :
    (x,y) ∈ results a v ↔
      ∃ c u w, a.connection.allows c = true ∧ a.payException.allows u = true ∧
      a.claimException.allows w = true ∧
      Matches x (Grounded a .payers v c u) ∧ Matches y (Grounded a .holders v c w) := by
  have logical (p q : Bool) : Matches p (q=true) ↔ q=p := by cases p <;> cases q <;> simp [Matches]
  simp only [results,Joint.collect,List.mem_map,Evidence.option_iff,Prod.mk.injEq,← grounds,logical]
  constructor
  · rintro ⟨c,h,u,k,w,l,g⟩; exact ⟨c,u,w,h,k,l,g⟩
  · rintro ⟨c,u,w,h,k,l,g⟩; exact ⟨c,h,u,k,w,l,g⟩

theorem noSplit (a : Input) (x y : Bool) (h : (x,y) ∈ results a .citation)
    (p : (a.debt.side .payers).plural = true) (k : (a.debt.side .holders).plural = true)
    (plain : a.contracts=[]) (law : a.byLaw=[])
    (u : a.payException=.no) (w : a.claimException=.no) : x=y := by
  obtain ⟨c,ex,ey,_,a₁,a₂,g,f⟩ := (joint ..).mp h
  simp [u,w,Evidence.allows] at a₁ a₂
  simp only [Matches,Grounded,← Parties.plural_iff,p,k,plain,law,a₁,a₂,Relates] at g f
  simp only [List.not_mem_nil,false_and,exists_false,false_or] at g f
  exact Bool.eq_iff_iff.mpr (g.trans f.symm)

end Dogma.Plural.JointDuty.Linkage
