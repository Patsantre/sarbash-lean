import Dogma.CessionBanTrials
set_option autoImplicit false
namespace Dogma.Cession.Ban

theorem hasReport (v u r e t b other s) (h : outcome v u r e t b other=some s) :
    resolved v u r e t b=some (reviewBasis v u r e t b) ∧
    (reviewBasis v u r e t b).defeated=false := by
  obtain ⟨g,hb,_,accepted⟩ := (outcome_iff ..).mp h
  obtain ⟨⟨d,hk,k,l⟩,m,n,x,y,hp,a,_⟩ := g
  have w : inspect r e.move t=.pass := (pass_iff ..).mpr ⟨m,n,x,y⟩
  exact ⟨by simp [resolved,confirmed,hb,certain,hk,Option.any,k,l,w,(trigger_iff ..).mpr hp,a],
    accepted⟩

theorem identified (v u r e t b other s) (h : outcome v u r e t b other=some s)
    (f : forced u b.sale=true) :
    ∃ n, e.cause=.auction b.sale e.move true n ∧ 0<n ∧ certain e t=true := by
  obtain ⟨g,k,_⟩ := (outcome_iff ..).mp h
  obtain ⟨⟨d,hk,l,o⟩,_,_,_,_,w,a,_⟩ := g
  rw [k] at f
  cases q : e.cause <;> rw [q] at f k w a <;>
    try (cases u <;> contradiction)
  next route recorded sold n =>
    change b.sale=route at k
    obtain ⟨_,rfl,rfl⟩ := w
    simp only [count] at a
    exact ⟨n,by rw [k],by omega,by simp [certain,hk,Option.any,l,o]⟩

namespace Trials
open Cession.Trials
def route : Sale := ⟨true,false⟩
def attempt (b : Basis) (u := sale true false) (ev := today) :=
  outcome .systematic .listed goods (event b) ev u true

theorem challenged :
    attempt (deal true true) (sale false false)=none ∧
    attempt (deal true true)=none ∧
    resolved .systematic .listed goods (event (deal true true)) today (sale true false)=none ∧
    attempt (.statute true true 6 100)=none ∧
    attempt (.auction route m false 100)=none ∧
    attempt (.auction route {m with id:=31} true 100)=none ∧
    attempt (.auction route {m with deal:=18} true 100)=none ∧
    attempt (.auction route m true 100) (sale false true)=none ∧
    attempt (.auction route m true 100) (sale true false) ⟨5,0⟩=none ∧
    attempt (.auction route m true 100)=some (splitAt goods m 100) ∧
    outcome .systematic .listed goods
      {event (.auction route m true 100) with known:=some ⟨8,1⟩} today (sale true false) true=none := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Cession.Ban
