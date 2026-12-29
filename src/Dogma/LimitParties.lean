import Dogma.LimitEpisode
import Dogma.DamagesComplete
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Injury.Selection

theorem originalParties (v w t u s es x e l a ps r z)
    (h : (r,z) ∈ settle v w t u s es x e l a ps) :
    t.obligation.debtor≠t.obligation.creditor ∧ 0<t.obligation.units :=
  distinctParties _ _ _ ((settled ..).mp h).1

theorem noParties (v w) (t : Event) (u s es x e l a ps)
    (d : t.obligation.debtor=t.obligation.creditor ∨ t.obligation.units=0) :
    settle v w t u s es x e l a ps=[] := by
  have k : joins t e a=false := by
    rw [← Bool.not_eq_true]
    intro h
    have g := distinctParties _ _ _ h
    rcases d with o|o
    · exact g.1 o
    · omega
  simp [settle,k]

namespace Trials
open Redress.Fault.Trials (day)
open Forfeit.Court.Total.Trials (pair)

def withAmount (u : Nat) (p := 3) :=
  let ev := {t with obligation:={t.obligation with creditor:=p,units:=u}}
  let fact := proveLoss 40
  let e := {fact with incident:={fact.incident with debt:=ev.obligation}}
  let values := {pair with charge:={pair.charge with creditor:=p},loss:={pair.loss with creditor:=p}}
  let action := {other with what:={other.what with party:=p}}
  settle .request .after ev (day 6) (day 6) [action] none e (capOn .missing) values []

theorem amountCases :
    withAmount 0=[] ∧ withAmount 100 2=[] ∧ withAmount 0 2=[] ∧
    withAmount 1=[(.offset,(15,5))] ∧ withAmount 100=[(.offset,(15,5))] ∧
    againstSelf 2=(false,false) ∧ againstSelf 3=(true,true) := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Injury.Selection
