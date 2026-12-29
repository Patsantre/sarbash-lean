import Dogma.CessionPast
import Dogma.FutureHorizon
import Dogma.CessionConsent
import Dogma.CreditorInterest
set_option autoImplicit false
namespace Dogma.Cession.Defence
open Mail

theorem zero (v r b xs k x period available learned submitted t) :
    atPeriod v r b xs k x period available learned submitted t=some 0 ↔
    period.through submitted=true ∧ submitted.through t=true ∧
    ∃ prior finish, review r b period xs=some prior ∧ review r b submitted xs=some finish ∧
      (response v finish b k (obstacle prior.current x) period available learned submitted t=false ∨
       prior.current.b.units=0) := by
  cases hp : period.through submitted <;> cases hs : submitted.through t <;>
    simp [atPeriod,hp,hs,Option.bind_eq_some]
  constructor
  · rintro ⟨p,m,f,l,e⟩
    refine ⟨p,m,f,l,?_⟩
    cases calc_ : response v f b k (obstacle p.current x) period available learned submitted t <;>
      simp_all
  · rintro ⟨p,m,f,l,e⟩
    exact ⟨p,m,f,l,by rcases e with a|a <;> simp [a]⟩

theorem moneyNeeded (v r b xs k x period available learned submitted t n) (pos : 0<n)
    (h : atPeriod v r b xs k x period available learned submitted t=some n) :
    ∃ prior finish, review r b period xs=some prior ∧ review r b submitted xs=some finish ∧
      Foreign.cashBond prior.current.b=true ∧ Foreign.cashBond finish.current.b=true := by
  obtain ⟨_,_,p,f,hp,hf,a,_⟩ := (snapshot _ _ _ _ _ _ _ _ _ _ _ _ pos).mp h
  obtain ⟨_,cash,_,_,act,c,_⟩ := (invoke ..).mp a
  exact ⟨p,f,hp,hf,cash,(Foreign.cashBond_iff ..).mpr ⟨act,c⟩⟩

namespace Trials
def negative (r : Right) := {r with b:={r.b with conduct:=.abstain}}
def tryAt (r : Right) (n : Nat) :=
  atPeriod .basis r letters (payments 2 n) .interest missing
    ⟨6,4⟩ ⟨6,4⟩ ⟨8,2⟩ ⟨9,5⟩ ⟨10,0⟩

theorem onlyPayment :
    tryAt right 40=some 60 ∧ tryAt (negative right) 40=some 0 ∧
    tryAt right 100=some 0 ∧ tryAt (negative right) 100=some 0 ∧
    tryAt {right with b:={right.b with object:=.thing 1}} 40=some 0 := by
  repeat' first | apply And.intro | rfl

open Prospect Prospect.Trials
def nonSale := {first with right:=negative first.right}
theorem sameObject :
    (Prospect.snapshot now group [first] first .one ⟨20,0⟩ ⟨20,0⟩ true true).isSome=true ∧
    Prospect.snapshot now group [nonSale] nonSale .one ⟨20,0⟩ ⟨20,0⟩ true true=none ∧
    Votes.permission first.right Cession.Trials.m {burden:=true}=true ∧
    Votes.permission nonSale.right Cession.Trials.m {burden:=true}=false ∧
    Votes.partialOK first.right {}=true ∧ Votes.partialOK nonSale.right {}=false := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Cession.Defence
