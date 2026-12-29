import Dogma.PenaltyInsteadTests
set_option autoImplicit false
namespace Dogma.Redress.Release.Penalty
open Forfeit



theorem unique (h w n x t) (p : closes h w n x t=true) :
    n=h.observe.day-x.suit.due.day ∧
    ∀ d, x.suit.due.day<d → d≤h.observe.day →
      (h.day d).file.breach.debt=x.suit.obligation ∧
      (h.day d).file.breach.event.day=d ∧
      (h.day d).file.breach.event.through h.observe=true ∧
      w d ∈ (Forfeit.status h.view h.strength h.title (h.day d) h.observe).options := by
  obtain ⟨bound,⟨a,b,_,_,eachDay⟩,_⟩ := (exact ..).mp p
  refine ⟨by omega,?_⟩
  intro d l r
  exact ⟨(eachDay d l r).trans bound.1,
    ((Forfeit.bill_iff ..).mp (assessed h w n x t p)).1 d (by omega) (by omega)⟩

def answer (h : History) (w : Choice) (x : Clause) (t : Moment) :=
  closes h w (h.observe.day-x.suit.due.day) x t

theorem answer_iff (h w x t) : answer h w x t=true ↔ ∃ n, closes h w n x t=true := by
  constructor
  · exact fun a => ⟨_,a⟩
  · rintro ⟨n,p⟩
    unfold answer
    exact (unique h w n x t p).1 ▸ p

namespace Tests
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open Forfeit.Trials (allDays)

def shortPay := {fee with terms:={fee.terms with count:=10},cash:=payment 10}

theorem boundaries :
    receipt account allDays 1 shortPay cut=some ⟨10,0,0⟩ ∧
    closes account allDays 1 shortPay cut=false ∧
    receipt account allDays 3 shortPay cut=some ⟨10,20,0⟩ ∧
    answer account allDays shortPay cut=false ∧
    closes {account with start:=3} allDays 1 shortPay cut=false ∧
    answer account allDays {fee with cash:={fee.cash with time:=⟨5,0⟩}} cut=false ∧
    answer account allDays {fee with cash:={fee.cash with time:=⟨3,1⟩}} cut=true ∧
    answer account allDays fee cut=true ∧ answer account allDays plain cut=false ∧
    (episode fee).sending=fee.cash ∧ volume own.obligation cut [(episode fee).sending]=0 := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Redress.Release.Penalty
