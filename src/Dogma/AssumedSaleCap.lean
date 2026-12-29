import Dogma.AssumedSales
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Dogma.Assumption.Defence.Price
open Obligations.DebtAssumption
open Aged

theorem ceiling (f : Defence.File) (p : Bill) (c u : Time) (b : Bool)
    (a : Trial) (h : f.priceClaims (money p) c u b=.ok a) :
    ∃ cap,f.claims c u (fun _ => id) none (some cap)=.ok a := by
  simp only [Obligations.DebtAssumption.File.priceClaims,bind,Except.bind,pure,Except.pure] at h
  split at h
  · cases h
  repeat' first | split at h | contradiction
  all_goals exact ⟨_,h⟩



theorem bounded (f : Defence.File) (r : Rights Key Person) (p : Option Bill)
    (c u : Time) (k : Series) (b : Bool) (a : Trial)
    (h : ∃ v, inspect f r p c u k b=.ok v ∧ v.hearing=some a)
    (z : Running Key Person f.debt.claim.quantity) (d : Decision)
    (ok : f.atTime c u=.ok (z,d)) (due : Ripe f c) (owes : d.mode.owesIncoming=true)
    (ne : f.agreement.ref.incoming≠f.agreement.ref.original) (bar : Expired f c) :
    a.remaining=z.account.remaining ∧
    (Filed f c d.effective → a.incomingMaturity=.timeBarred ∧ a.againstIncoming=none) ∧
    (¬Filed f c d.effective → a.incomingMaturity=.enforceable ∧
       ∃ n,n≤a.remaining ∧ a.againstIncoming=demand f n) := by
  obtain ⟨x,_,_,bill,_⟩ := origin _ _ _ _ _ _ _ _ h
  obtain ⟨m,j⟩ := ceiling _ _ _ _ _ _ bill
  have names := ((auditAt ..).mp h).1
  have g := remaining f c u (some m) z d ok due owes names
  simp only [decided,Roll.useCase,(Roll.names ..).mpr names,if_true,j,Except.toOption,Option.map,Option.some.injEq,Prod.mk.injEq] at g
  have e := effect f c d.effective ne due
  refine ⟨g.1,?_,?_⟩
  · intro w
    have l := e.1.mpr ⟨bar,w⟩
    exact ⟨g.2.1.trans l,g.2.2.trans (by rw [l]; rfl)⟩
  · intro w
    have l := e.2.mpr (fun x => w x.2)
    refine ⟨g.2.1.trans l,min z.account.remaining m,?_,g.2.2.trans (by rw [l];rfl)⟩
    rw [g.1]
    exact Nat.min_le_left _ _
end Dogma.Assumption.Defence.Price
