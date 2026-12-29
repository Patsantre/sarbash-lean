import Dogma.OfferEntirePart
set_option autoImplicit false
namespace Dogma.Foreign.PartialDefence.Before.Entire
open Actor PersonalOffer

def additionally (a : Ledger) (o : Option File) := do
  let f ← active a o
  if admissible a && aligned a f && fragment f.t && available f.t f.cut f.answers then
    (single (given f.t f.cut f.answers)).map (outcome a f.t)
  else none

def Extra (a : Ledger) (o : Option File) (z : Outcome) :=
  Valid a ∧ ∃ f, active a o = some f ∧ Coherent a f ∧ Fragment f.t ∧
    available f.t f.cut f.answers = true ∧ ∃ c, Observed f c ∧ outcome a f.t c = z

theorem additional_iff (a o z) : additionally a o = some z ↔ Extra a o z := by
  cases e : active a o with
  | none => simp [additionally,Extra,e]
  | some f =>
    simp only [additionally,e,bind,Option.some_bind,Extra,Option.some.injEq,
      exists_eq_right]
    split
    · next h =>
      simp only [Bool.and_eq_true,admissible_iff,aligned_iff,fragment_iff] at h
      simp [Option.map_eq_some',seen_iff,h]
    · next h =>
      simp only [Bool.and_eq_true,admissible_iff,aligned_iff,fragment_iff] at h
      refine iff_of_false (by simp) ?_
      rintro ⟨u,_,rfl,w,k,l,_⟩
      exact h ⟨⟨⟨u,w⟩,k⟩,l⟩

theorem outside {a o z} (h : Extra a o z) (v : Reading) :
    Before.read v a o = none := by
  obtain ⟨_,f,u,_,k,_⟩ := h
  cases y : Before.read v a o with
  | none => rfl
  | some b =>
    rcases ((Before.read_iff ..).mp y).2 with ⟨e,_⟩ | ⟨f',r,g,_,j,_⟩
    · rw [e] at u; contradiction
    have eq := Option.some.inj (g.symm.trans u)
    subst f'
    exact (distinct k ((review_iff ..).mp j).1).elim

def read (v : Reading) (a : Ledger) (o : Option File) :=
  match Before.read v a o with
  | some z => some z
  | none => additionally a o

theorem former {v a o z} (ok : Before.read v a o = some z) :
    read v a o = some z := by rw [read,ok]

theorem read_iff (v a o z) :
    read v a o = some z ↔ Answer v a o z ∨ Extra a o z := by
  rw [read,←Before.read_iff]
  cases h : Before.read v a o with
  | none => simp [additional_iff]
  | some u =>
    exact ⟨Or.inl,fun g => g.elim id (fun k => ((by
      have n := outside k v
      rw [h] at n
      contradiction) : False).elim)⟩

theorem third {v a o z} (ok : read v a o = some z) (d) :
    (d ∈ z.demands ∧ d.against = a.third) ↔
      ∃ p, a.contract = some p ∧ Independent a p ∧ (promise p).answer = d := by
  rcases (read_iff ..).mp ok with old|⟨h,f,_,_,_,_,c,_,rfl⟩
  · exact Before.against ((Before.read_iff ..).mpr old) d
  rw [owing]
  constructor
  · rintro ⟨⟨_,rfl⟩|q,u⟩
    · exact (h.2.1 u.symm).elim
    · exact q
  rintro ⟨p,w,k,rfl⟩
  exact ⟨.inr ⟨p,w,k,rfl⟩,k.2.2.2.1⟩

theorem informed {v a o z} (ok : read v a o = some z) (e) :
    e ∈ z.learned ↔ Informed a e := by
  rcases (read_iff ..).mp ok with old|⟨_,_,_,_,_,_,_,_,rfl⟩
  · exact Before.informed ((Before.read_iff ..).mpr old) e
  exact Before.knowledge ..

theorem unpaid {a o z} (h : Extra a o z)
    (unseen : ∀ r b, z.receipt = some (r,b) → r.seen ≠ some .accept) :
    z.demands = (before a).demands := by
  obtain ⟨ok,f,_,_,_,_,c,_,rfl⟩ := h
  have no : c ≠ some .accept := unseen _ _ rfl
  have pos := Nat.ne_of_gt ok.2.2.2.1
  cases a with
  | mk d p t es ls g =>
    simp [outcome,paid,no,Verification.stillOwed,settle,before,pos] at *

end Dogma.Foreign.PartialDefence.Before.Entire
