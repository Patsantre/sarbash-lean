import Dogma.OffsetSameObject



set_option autoImplicit false
namespace Dogma.Offset.CommonObject.Worth

abbrev Price := Object → Nat
def Positive (r : Price) := ∀ a, 0 < r a
def Even (a b : Object) (x y : Nat) := ∀ r : Price, Positive r → x * r a = y * r b
def apart (b : Object) : Price := fun i => if i=b then 2 else 1

theorem positive (b) : Positive (apart b) := by
  intro i
  unfold apart
  split <;> decide

theorem disputes {a b : Object} {x : Nat} (h : 0 < x) (w : a ≠ b) :
    (∃ r : Price, Positive r ∧ x * r a = x * r b) ∧
    (∃ r : Price, Positive r ∧ x * r a < x * r b) ∧
    (∃ r : Price, Positive r ∧ x * r a > x * r b) := by
  refine ⟨⟨fun _ => 1,fun _ => Nat.zero_lt_succ _,rfl⟩,
    ⟨apart b,positive b,?_⟩,⟨apart a,positive a,?_⟩⟩
  · simp [apart,w]; omega
  · simp [apart,Ne.symm w]; omega

theorem even_iff (a b : Object) (x y : Nat) :
    Even a b x y ↔ x=y ∧ (x=0 ∨ a=b) := by
  constructor
  · intro h
    have same : x=y := by simpa using h (fun _ => 1) (fun _ => Nat.zero_lt_succ _)
    subst y
    refine ⟨rfl, ?_⟩
    by_cases z : x=0
    · exact .inl z
    right
    by_cases w : a=b
    · exact w
    obtain ⟨r,t,d⟩ := (disputes (Nat.pos_of_ne_zero z) w).2.1
    exact False.elim ((Nat.ne_of_lt d) (h r t))
  · rintro ⟨rfl,rfl | rfl⟩ r _
    · simp
    · rfl

def UnitKind (a : Claim) :=
  (∃ u, a.b.object=.money u) ∨ ((∃ u, a.b.object=.thing u) ∧ a.fungible=true)

theorem standard (a b : Claim) {n : Nat} (h : 0<n) :
    sameKind a b = true ↔
    UnitKind a ∧ UnitKind b ∧ Even a.b.object b.b.object n n := by
  rw [kind_iff,even_iff]
  have nz := Nat.ne_of_gt h
  constructor
  · rintro ⟨e,m|⟨c,f,g⟩⟩
    · exact ⟨.inl m,.inl (by rwa [←e]),rfl,.inr e⟩
    · exact ⟨.inr ⟨c,f⟩,.inr ⟨by rwa [←e],g⟩,rfl,.inr e⟩
  · rintro ⟨m,k,_,e⟩
    have eq := e.resolve_left nz
    refine ⟨eq,?_⟩
    rcases m with u|⟨⟨i,a'⟩,f⟩
    · exact .inl u
    rcases k with ⟨j,b'⟩|⟨_,g⟩
    · rw [a',b'] at eq
      contradiction
    · exact .inr ⟨⟨i,a'⟩,f,g⟩

theorem charged {v d t z} (hit : single v d t=some z) :
    0 < z.net ∧ d.active.b.units-z.counter=z.net ∧ d.passive.b.units-z.left=z.net ∧
      Even d.active.b.object d.passive.b.object
        (d.active.b.units-z.counter) (d.passive.b.units-z.left) := by
  obtain ⟨e,n,h,_,p,q,_,r,_⟩ := (one_iff ..).mp hit
  simp only [sheet,Assets.start,Nat.zero_add] at p q r
  have a : d.active.b.units-z.counter=z.net := by omega
  have b : d.passive.b.units-z.left=z.net := by omega
  refine ⟨by omega,a,b,?_⟩
  rw [a,b,even_iff]
  exact ⟨rfl,.inr e.2.2.1⟩

open Triangle Triangle.ByAssignment.Current
theorem indirect {v r f n t cut s z}
    (h : Triangle.ByAssignment.Current.Verified.report v r f n t cut=.ok (.posted s z))
    (q : Nat) :
    Even f.counter.b.object (material f s).b.object q q := by
  rw [even_iff]
  exact ⟨rfl,.inr ((kind_iff ..).mp ((material_iff ..).mpr
    (transfer _ _ _ _ _ _ _ _ h).1)).1⟩

theorem unshared (a : Object) {x : Nat} (h : 0 < x) :
    Even a a x x ∧ ∃ r s : Price, Positive r ∧ Positive s ∧ x * r a ≠ x * s a := by
  refine ⟨fun _ _ => rfl,fun _ => 1,fun _ => 2,fun _ => Nat.zero_lt_succ _,
    fun _ => Nat.zero_lt_succ _,?_⟩
  change x * 1 ≠ x * 2
  omega
end Dogma.Offset.CommonObject.Worth

namespace Dogma.Offset.Register.Audit.Dates.Roles
open CommonObject CommonObject.Worth

theorem valueEntry (g m r p v w es d rows) (ok : review g m r p v w es d=.ok rows)
    (x z ds l i a b n) (mem : (x,some (z,ds)) ∈ rows) (inside : l ∈ z.lines)
    (net : l.action=.net i a b n) :
    ∃ f, r.acts i=some f ∧ a=f.d.active.b.key ∧ b=f.d.passive.b.key ∧
      Even f.d.active.b.object f.d.passive.b.object n n := by
  obtain ⟨f,c,u,t,q,_⟩ := everyNet _ _ _ _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ mem inside net
  exact ⟨f,c,u,t,(even_iff ..).mpr ⟨rfl,.inr ((kind_iff ..).mp ((material_iff ..).mpr q)).1⟩⟩
end Dogma.Offset.Register.Audit.Dates.Roles
