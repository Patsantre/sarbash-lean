import Dogma.Distinct
import Dogma.Parties
import Dogma.Quotation
import Obligations.PluralObligation




set_option autoImplicit false
namespace Dogma.Plural
open Parties

inductive SideKind where | payers | holders
  deriving Repr, DecidableEq

structure File where
  group : Group
  key : Key
  deal : Deal
  source : Key
  basis : Ground
  object : Object
  face : Nat
  deriving Repr, DecidableEq

def File.side (f : File) : SideKind → Side
  | .payers => f.group.payers
  | .holders => f.group.holders

def File.route (f : File) (d k : Person) : Bond :=
  ⟨f.key,f.deal,f.source,f.basis,d,k,.doAct,f.object,f.face⟩

def wellFormed (f : File) :=
  Many.distinct f.group.payers.ids && Many.distinct f.group.holders.ids &&
    f.group.payers.ids.all (fun d => !f.group.holders.member d) && decide (0 < f.face)

def Frame (f : File) :=
  Many.Distinct f.group.payers.ids ∧ Many.Distinct f.group.holders.ids ∧
    (∀ d ∈ f.group.payers.ids, d ∉ f.group.holders.ids) ∧ 0 < f.face

theorem frame_iff (f : File) : wellFormed f = true ↔ Frame f := by
  have n (d : Person) : f.group.holders.member d = false ↔ d ∉ f.group.holders.ids := by
    rw [← member_iff]; cases f.group.holders.member d <;> decide
  simp [wellFormed,Frame,Many.distinct_iff,List.all_eq_true,n,and_assoc]

def external (f : File) (d k : Person) := f.group.payers.member d && f.group.holders.member k
def internal (f : File) (s : SideKind) (p q : Person) :=
  (f.side s).member p && (f.side s).member q && p != q

theorem endpoints (f : File) (d k : Person) :
    external f d k = true ↔ d ∈ f.group.payers.ids ∧ k ∈ f.group.holders.ids := by
  simp [external,member_iff]

theorem inside (f : File) (s : SideKind) (p q : Person) :
    internal f s p q = true ↔ p ∈ (f.side s).ids ∧ q ∈ (f.side s).ids ∧ p ≠ q := by
  simp [internal,member_iff,and_assoc]

theorem separate (f : File) (h : Frame f) (d k : Person) (a : external f d k = true) :
    d ≠ k ∧ ∀ s, internal f s d k = false := by
  obtain ⟨x,y⟩ := (endpoints _ _ _).mp a
  have m := h.2.2.1
  refine ⟨fun e => m d x (e.symm ▸ y),?_⟩
  intro s
  cases b : internal f s d k
  · rfl
  · have c := (inside _ _ _ _).mp b
    cases s with
    | payers => exact False.elim (m k c.2.1 y)
    | holders => exact False.elim (m d x c.1)

theorem inhabited (f : File) : ∃ d k, external f d k = true := by
  obtain ⟨d,k,h⟩ := represented f.group
  exact ⟨d,k,by simp [external,h]⟩



structure Ratio where
  total : Nat
  count : Nat
  deriving Repr, DecidableEq

def Ratio.integer (q : Ratio) := (Scale.mk 1 q.count).exact q.total
theorem integer_iff (q : Ratio) (n : Nat) :
    q.integer = some n ↔ 0 < q.count ∧ n * q.count = q.total := by
  simp [Ratio.integer,Scale.exact_iff]

def defaultPart (f : File) (s : SideKind) (p : Person) :=
  if wellFormed f && (f.side s).member p then
    some (Ratio.mk f.face (f.side s).ids.length) else none

theorem default_iff (f : File) (s : SideKind) (p : Person) (q : Ratio) :
    defaultPart f s p = some q ↔ Frame f ∧ p ∈ (f.side s).ids ∧
      q.total = f.face ∧ q.count = (f.side s).ids.length := by
  cases q
  simp only [← frame_iff,← member_iff,defaultPart]
  cases wellFormed f <;> cases (f.side s).member p <;> simp
  exact and_congr eq_comm eq_comm

theorem integer_part (f : File) (s : SideKind) (p : Person) (n : Nat) :
    (defaultPart f s p).bind Ratio.integer = some n ↔
      Frame f ∧ p ∈ (f.side s).ids ∧ n * (f.side s).ids.length = f.face := by
  have l : 0 < (f.side s).ids.length := Nat.zero_lt_succ _
  simp only [← frame_iff,← member_iff,defaultPart]
  cases wellFormed f <;> cases (f.side s).member p <;> simp [Option.bind,integer_iff,l]

theorem full_total (q : Ratio) (n : Nat) (h : q.integer = some n) :
    Obligations.PluralObligation.sumMembers q.count (fun _ => n) = q.total := by
  rw [Obligations.PluralObligation.sumConstant,Nat.mul_comm]
  exact ((integer_iff q n).mp h).2

theorem saved_division (n face : Nat) (pos : 0 < n) :
    (Obligations.PluralObligation.Division.equal? n face).isSome = true ↔
      ∃ amount, (Ratio.mk face n).integer = some amount := by
  unfold Obligations.PluralObligation.Division.equal?
  simp only [Obligations.PluralObligation.sumConstant,integer_iff,pos,true_and]
  split
  · next h => exact ⟨fun _ => ⟨face/n,(Nat.mul_comm _ _).trans h⟩,fun _ => rfl⟩
  · next h =>
      constructor
      · intro u; contradiction
      · rintro ⟨x,e⟩
        have m := Nat.div_eq_of_eq_mul_left pos e.symm
        rw [m,Nat.mul_comm] at h
        exact False.elim (h e)

def money (g : Group) (n := 100) : File := ⟨g,7,17,1,.agreement,.money 1,n⟩
def tractor := money ⟨⟨10,[]⟩,⟨20,[21]⟩,.another⟩
def house := money ⟨⟨10,[11]⟩,⟨20,[]⟩,.another⟩
def trio := money ⟨⟨10,[11,12]⟩,⟨20,[]⟩,.borrowing⟩
def bothSides := money syndicate 5

theorem examples :
    defaultPart tractor .holders 21 = some ⟨100,2⟩ ∧ defaultPart house .payers 11 = some ⟨100,2⟩ ∧
    defaultPart house .payers 20 = none ∧ (defaultPart trio .payers 12).bind Ratio.integer = none ∧
    defaultPart trio .payers 12 = some ⟨100,3⟩ ∧ external bothSides 11 20 = true ∧
    internal bothSides .payers 10 11 = true ∧ internal bothSides .holders 20 21 = true ∧
    wellFormed (money ⟨⟨10,[10]⟩,⟨20,[]⟩,.another⟩) = false ∧
    wellFormed (money ⟨⟨10,[11]⟩,⟨11,[]⟩,.another⟩) = false := by decide

end Dogma.Plural
