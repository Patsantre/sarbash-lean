import Dogma.WindupReach



set_option autoImplicit false
namespace Dogma.Windup.Security.Reach.Unripe
open Dossier

theorem before (v z ds c s) (h : 0<covered v z ds c s) :
    z.bond.due.earlier z.book.entry.when=true ∧ ds≠[] := by
  obtain ⟨j,p⟩ := (actualClaim ..).mp h
  obtain ⟨_,_,_,_,a⟩ := (coverage ..).mp p
  rcases a with a|⟨_,d,u,_,_,_,_,_,_,r,_,b,_⟩
  · contradiction
  refine ⟨?_,fun g => by simp [g] at u⟩
  rcases b with b|⟨_,b⟩
  · simp only [Moment.before_iff] at b r ⊢
    omega
  · exact b ▸ r

theorem zero (v z ds c s e n)
    (closed : (report v z ds c s e).closed=some n) (linked : link z=true)
    (no : z.bond.due.earlier z.book.entry.when=false ∨ ds=[]) :
    (report v z ds c s e).preserved=some 0 := by
  refine (exception_iff ..).mpr ⟨⟨n,closed⟩,linked,?_⟩
  apply Classical.byContradiction
  intro h
  obtain ⟨r,t⟩ := before _ _ _ _ _ (Nat.pos_of_ne_zero h)
  rcases no with m|m
  · exact Bool.false_ne_true (m.symm.trans r)
  · exact t m

open Windup.Tests (backing petition)
def run (t : Moment) (ds:=[petition 1]) :=
  trial {backing with bond:={backing.bond with due:=t}} ds

theorem dates :
    run ⟨12,0⟩=⟨.ended,some 7,some 5⟩ ∧
    run ⟨12,1⟩=⟨.ended,some 7,some 0⟩ ∧
    run ⟨12,2⟩=⟨.ended,some 7,some 0⟩ ∧
    run ⟨13,0⟩=⟨.ended,some 7,some 0⟩ ∧
    run ⟨12,2⟩ []=⟨.ended,some 7,some 0⟩ ∧
    run ⟨13,0⟩ []=⟨.ended,some 7,some 0⟩ ∧
    trial {backing with bond:={backing.bond with opens:=⟨13,0⟩}} []=⟨.ended,some 7,none⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Windup.Security.Reach.Unripe
