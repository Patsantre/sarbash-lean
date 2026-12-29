import Dogma.RemainingCredit
set_option autoImplicit false
namespace Dogma.Redress.Cooperate
open DefaultTime

theorem parties (v c g) (h : current v c g=true) :
    g.debtor=c.claim.debtor ∧ g.creditor=c.claim.creditor ∧ g.creditor≠g.debtor := by
  have m := (active_iff ..).mp ((Bool.and_eq_true ..).mp
    ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp h).1).1).2
  obtain ⟨_,_,k,d,ne,_⟩ := m
  exact ⟨d,k,by rw [d,k];exact ne⟩

theorem allOmissions (c : Case)
    (kind : ∀ g ∈ c.blocked, ∃ s n, g.response=.omission s n) :
    ordinary true c=true ↔ Open c ∧ c.readyWithHelp=true ∧ c.noOtherWay=true ∧
    ∃ g ∈ c.blocked, Current c.claim c.cut g ∧ ∃ s, g.response=.omission s true ∧
      (s=.terms ∨ s=.law ∨ s=.habit ∨ s=.nature) := by
  rw [ordinary,List.any_eq_true]
  constructor
  · rintro ⟨g,mem,ok⟩
    obtain ⟨s,n,e⟩ := kind g mem
    obtain ⟨o,r,now,b,t,why⟩ := (omission_iff c g s n e).mp ok
    exact ⟨o,r,b,g,mem,now,s,t ▸ e,why⟩
  · rintro ⟨o,r,b,g,mem,now,s,e,why⟩
    exact ⟨g,mem,(omission_iff c g s true e).mpr ⟨o,r,now,b,rfl,why⟩⟩

theorem certificate (v c start due g p stop z)
    (h : RemainingCredit.certified v c start due g p stop=some z) :
    ordinary v c=true ∧ g.debtor=c.claim.debtor ∧ g.creditor=c.claim.creditor ∧
    g.creditor≠g.debtor ∧ z.debt=c.claim := by
  obtain ⟨ok,m,_,_,_,_,rfl⟩ := (RemainingCredit.attached_iff ..).mp h
  obtain ⟨d,k,ne⟩ := parties v c g ok
  exact ⟨(List.any_eq_true ..).mpr ⟨g,m,ok⟩,d,k,ne,rfl⟩

namespace Trials
def forWhom (d n : Person) :=
  let g := {missing with debtor:=n}
  let c := {noOrder with claim:={noOrder.claim with debtor:=d},blocked:=[g]}
  (ordinary true c,(RemainingCredit.certified true c (fun _ => 0) ⟨5,0⟩ g ⟨0,100⟩ ⟨11,0⟩).isSome)

theorem identified :
    forWhom 10 10=(true,true) ∧ forWhom 30 10=(false,false) ∧
    forWhom 20 10=(false,false) ∧ forWhom 20 20=(false,false) ∧
    forWhom 30 30=(true,true) ∧ forWhom 10 30=(false,false) := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Redress.Cooperate
