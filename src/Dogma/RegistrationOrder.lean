import Dogma.ReturnedDebt
set_option autoImplicit false
namespace Dogma.Deposit.Returned.Registration
open Mercy.Notice Ledger




def land : Move → Bool
  | .title _ => true
  | _ => false

def follows (x : CaseFile) (u : Moment) :=
  x.xs.all fun a => a.time.earlier u || (land a.what.move && u.earlier a.time)

theorem follows_iff (x u) : follows x u=true ↔
    ∀ a ∈ x.xs, a.time.earlier u=true ∨
      (∃ k, a.what.move=.title k) ∧ u.earlier a.time=true := by
  have b (m : Move) : land m=true ↔ ∃ k, m=.title k := by cases m <;> simp [land]
  simp [follows,List.all_eq_true,b]

theorem covers {x u} (h : afterFile x u=true) : follows x u=true := by
  exact (follows_iff ..).mpr fun a j => Or.inl ((List.all_eq_true ..).mp h a j)

theorem beforeCash {x u a} (h : follows x u=true)
    (j : a ∈ payments x.xs) : a.time.earlier u=true := by
  obtain ⟨mem,y⟩ := List.mem_filter.mp j
  rcases (follows_iff ..).mp h a mem with b | ⟨⟨k,hk⟩,_⟩
  · exact b
  · simp [hk,withdrawal] at y

def testing (order : CaseFile → Moment → Bool) (x : CaseFile) (t : Moment) :=
  x.sale.refusal.isNone && x.xs.all (fun e => e.time.through t) &&
  EventKeys.distinct (jointKeys x.d x.xs x.letter ++ x.paid.map Item.uid) &&
  decide (0<x.limit ∧ x.limit≤x.f.debt.units) &&
  order x x.letter.message.time && x.letter.message.time.through t &&
  x.letter.delivery.any (fun u => u.through t) &&
  x.letter.mailed.all (fun e => Forgiveness.replies x.f.debt x.letter e && e.time.through t) &&
  x.paid.all fun e => e.time.through t && x.f.debt.direct e && order x e.time &&
    e.time != x.letter.message.time

def aligned := testing follows

theorem relaxed {x t} (h : separates x t=true) : aligned x t=true := by
  change testing afterFile x t=true at h
  unfold aligned
  simp only [testing,Bool.and_eq_true,List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨initial,date⟩,b⟩,c⟩,letters⟩,paid⟩ := h
  refine ⟨⟨⟨⟨⟨initial,covers date⟩,b⟩,c⟩,letters⟩,?_⟩
  intro p j
  obtain ⟨⟨y,z⟩,w⟩ := paid p j
  exact ⟨⟨y,covers z⟩,w⟩

theorem prior {x t} (h : aligned x t=true) :
    ∀ a ∈ payments x.xs, a.time.earlier x.letter.message.time=true ∧
      ∀ p ∈ x.paid, a.time.earlier p.time=true := by
  simp only [aligned,testing,Bool.and_eq_true,List.all_eq_true] at h
  exact fun _ j => ⟨beforeCash h.1.1.1.1.2 j,fun p i => beforeCash (h.2 p i).1.2 j⟩

end Dogma.Deposit.Returned.Registration
