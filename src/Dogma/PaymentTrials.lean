import Dogma.PaymentTitle
set_option autoImplicit false
namespace Dogma.Personal.Transfer

theorem protection (f t z) (ok : result f t=some z)
    (s : Rank.Estate) (live : s.passes=true) (accepted : s.accepted=true)
    (known : s.death.through t=true) (r) (small : r≤Rank.possible s f.paid.attributed) :
    Rank.dossier s t f.primary.b.units (remaining f) f.paid.attributed r=
      some (min f.primary.b.units (remaining f),z.held,z.successor.units,
         Rank.possible s z.successor.units-r,z.successor.units-r) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cap,lim,_⟩ := ((title ..).mp ok).1
  obtain ⟨_,_,_,_,_,_,pay,balance,_⟩ := extent _ _ _ ok
  have eq : f.primary.b.units-f.paid.attributed=z.held := by omega
  simp [Rank.dossier,live,accepted,known,pay,eq,small,Nat.le_min.mpr ⟨lim,cap⟩]

theorem moneyGate (r m p s t v k e) (own : ∃ i j, k=.surety i j ∨ k=.pledger i j)
    (h : Cession.change r ⟨m,.expense k p,e⟩ t v=some s) :
    Pecuniary r.b ∧ p.delivery.what.object=r.b.object ∧
    s.acquired.b.conduct=.doAct ∧ s.acquired.b.object=p.delivery.what.object := by
  obtain ⟨_,_,_,_,_,⟨_,a,b⟩,_,_,_,c,_⟩ := (Cession.change_iff ..).mp h
  have cash : Pecuniary r.b := by obtain ⟨_,_,h|h⟩ := own <;> subst k <;> exact b.1
  have obj := a.2.2.2.2.2.2.1
  rw [c]
  exact ⟨cash,obj,cash.1,obj.symm⟩

namespace Trial
open Comparison
def two (f : Fund) :=
  ((result f whenPaid).map (fun z => (z.successor.units,z.held)),
   (Cession.change f.primary (entry f) whenPaid true).map (fun s => (s.acquired.b.units,s.prior.b.units)))
def switch := {credit 40 with paid:={(credit 40).paid with delivery:={(credit 40).paid.delivery with
  what:={(credit 40).paid.delivery.what with object:=.money 2}}}}
def extra := {credit 101 with paid:={(credit 101).paid with attributed:=100}}

theorem sameRight :
    two (credit 40)=(some (40,60),some (40,60)) ∧
    two (altered (credit 40) (.money 1) .abstain)=(none,none) ∧
    two (altered (credit 40) (.work 9) .doAct)=(none,none) ∧ two switch=(none,none) ∧
    two extra=(some (100,0),some (100,0)) ∧
    two (credit 101)=(none,some (100,0)) ∧
    two {credit 40 with active:=false}=(none,some (40,60)) ∧
    result (credit 40) ⟨2,0⟩=none ∧
    Cession.change (credit 40).primary (entry (credit 40)) ⟨2,0⟩ true=none := by
  repeat' first | apply And.intro | rfl

theorem jointTitle :
    let g := Papers.EvidenceTest.revised 12 2
    two g=(none,none) ∧ two {g with secured:=g.primary.b}=(some (40,60),some (40,60)) ∧
    two (Papers.EvidenceTest.revised 11 2)=(none,none) ∧
    two (Papers.EvidenceTest.revised 12 1)=(none,none) := by
  dsimp only; repeat' first | apply And.intro | rfl

open Cession.Trials
theorem giver :
    who (claim 100) (event (.expense (.pledger (claim 100).b 6) (pay 60))) cut=(6,60,40) ∧
    who {claim 100 with b:={(claim 100).b with conduct:=.abstain}}
      (event (.expense (.pledger (claim 100).b 6) (pay 60))) cut=(3,0,100) ∧
    who (claim 100) (event (.expense (.pledger (claim 100).b 2) (pay 60))) cut=(3,0,100) ∧
    who (claim 100) (event (.expense (.pledger (claim 100).b 6) (pay 60))) ⟨5,0⟩=(3,0,100) := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Personal.Transfer
