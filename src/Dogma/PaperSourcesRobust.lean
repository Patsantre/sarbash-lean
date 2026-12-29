import Dogma.PaperSourcesDecision



set_option autoImplicit false
namespace Dogma.Personal.Papers.Listing.Sources.Robust
open Transfer Exceptions
open Transfer.Collateral (Case)

abbrev Choice := Clause → Bool
def low : Choice := fun _ => false
def high : Choice := fun _ => true
def fill (w : Choice) (x : Clause) : Clause :=
  {x with effective:=match x.effective with
    | .unknown => if w x then .yes else .no
    | e => e}
def close (w : Choice) (b : Case) := {b with clauses:=b.clauses.map (fill w)}

theorem position_iff (w a b q s) :
    Position a (close w b) q s ↔
    ∃ x ∈ b.clauses, Addresses a b q x ∧ x.suppress=s ∧
      (x.effective=.yes ∨ x.effective=.unknown ∧ w x=true) := by
  have p (x) : (fill w x).effective=.yes ↔
      x.effective=.yes ∨ x.effective=.unknown ∧ w x=true := by
    cases e : x.effective <;> cases k : w x <;> simp [fill,e,k]
  constructor
  · rintro ⟨u,m,h,r,y⟩
    obtain ⟨x,t,rfl⟩ := List.mem_map.mp m
    exact ⟨x,t,h,r,(p x).mp y⟩
  · rintro ⟨x,t,h,r,y⟩
    exact ⟨fill w x,List.mem_map.mpr ⟨_,t,rfl⟩,h,r,(p x).mpr y⟩

theorem certain (w a b q) :
    Certain a (close w b) q ↔ ∀ x ∈ b.clauses, Addresses a b q x → x.effective≠.conflict := by
  constructor
  · intro h x m j
    have v := (h (fill w x) (List.mem_map.mpr ⟨x,m,rfl⟩) j).2
    intro e
    apply v
    simp [fill,e]
  · intro h y m j
    obtain ⟨x,t,rfl⟩ := List.mem_map.mp m
    have z := h x t j
    cases e : x.effective <;> cases k : w x <;> simp_all [fill]

theorem below {a b q s} (w) (h : Position a (close low b) q s) :
    Position a (close w b) q s := by
  obtain ⟨x,m,t,r,u⟩ := (position_iff ..).mp h
  exact (position_iff ..).mpr ⟨x,m,t,r,.inl (u.resolve_right (by simp [low]))⟩

theorem above {a b q s w} (h : Position a (close w b) q s) :
    Position a (close high b) q s := by
  obtain ⟨x,m,t,r,u⟩ := (position_iff ..).mp h
  exact (position_iff ..).mpr ⟨x,m,t,r,u.imp_right fun i => ⟨i.1,rfl⟩⟩

def decideRule (a b q) :=
  let p := retain a (close low b) q
  if p == retain a (close high b) q then p else none

theorem decide_iff (a b q t) :
    decideRule a b q=some t ↔ ∀ w, Regular a (close w b) q t := by
  have eq : decideRule a b q=some t ↔
      Regular a (close low b) q t ∧ Regular a (close high b) q t := by
    simp only [←retain_iff]
    dsimp only [decideRule]
    split
    · next h => rw [beq_iff_eq] at h; simp [h]
    · next h =>
      exact iff_of_false (by simp) fun x => h ((beq_iff_eq ..).mpr (x.1.trans x.2.symm))
  rw [eq]
  constructor
  · rintro ⟨⟨c,_,p⟩,⟨_,u,f⟩⟩ w
    exact ⟨(certain ..).mpr ((certain ..).mp c),
      fun z => u ⟨above z.1,above z.2⟩,fun z => f.mp (above z),fun z => below w (p.mpr z)⟩
  · exact fun h => ⟨h low,h high⟩

theorem neverVacant (a b q t) (h : decideRule a b q=some t) :
    ∃ w, retain a (close w b) q=some t := ⟨low,(retain_iff ..).mpr ((decide_iff ..).mp h low)⟩

theorem unchanged (a b q t) (h : retain a b q=some t) : decideRule a b q=some t := by
  obtain ⟨c,e,u⟩ := (retain_iff ..).mp h
  apply (decide_iff ..).mpr
  intro w
  have iff (s) : Position a (close w b) q s ↔ Position a b q s := by
    rw [position_iff]
    constructor
    · rintro ⟨x,m,j,r,k⟩
      exact ⟨x,m,j,r,k.resolve_right (fun z => (c x m j).1 z.1)⟩
    · rintro ⟨x,m,j,r,k⟩
      exact ⟨x,m,j,r,.inl k⟩
  exact ⟨(certain ..).mpr (fun x m j => (c x m j).2),
    fun z => e ⟨(iff _).mp z.1,(iff _).mp z.2⟩,(iff true).trans u⟩
end Dogma.Personal.Papers.Listing.Sources.Robust
