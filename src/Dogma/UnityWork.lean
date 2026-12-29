import Dogma.NaturePersonal
import Dogma.OrderMissedTests
import Dogma.UnityRoles
set_option autoImplicit false
namespace Dogma.Unity.Work
open Redress.Nature Redress.Actors.Work

theorem personal (v s t xs m l n) :
    Personal.consider v s t xs m=true ↔
    rule s.obligation l n=.separate ∧ accepts v {s with specific:=Redress.Nature.Trials.express xs} t m=true := by
  simp [Personal.consider,separate]

theorem offered (x l n) :
    given x=true ↔ Actor.Commissioned x.frame ∧ Actor.Outsider x.frame ∧
    rule x.frame.principal l n=.separate := by rw [order,separate]

theorem cannot (v s t xs m l n) (h : rule s.obligation l n≠.separate) :
    Personal.consider v s t xs m=false := by
  rw [←Bool.not_eq_true,personal _ _ _ _ _ l n];simp [h]

theorem refused (x v a z p f e b l n) (h : rule x.frame.principal l n≠.separate) :
    given x=false ∧ compelled x=false ∧ examine x v a z p=none ∧
    recover x v a z p=none ∧ Missed.review x f e b=none := by
  have s : x.frame.principal.debtor=x.frame.principal.creditor := by
    by_cases k : x.frame.principal.debtor=x.frame.principal.creditor
    · exact k
    · exact False.elim (h ((separate ..).mpr k))
  simp [given,compelled,examine,present,recover,decideCase,Missed.review,Missed.valid,s]

theorem transferred (r e t a l n q z) (k : toSelf r e t a l n=some (q,z)) :
    q.acquired.b.debtor=q.acquired.b.creditor ∧
    (z=.gone ∨ z=.retained) ∧
    ∀ v (s : Suit) u xs m, s.obligation=q.acquired.b → Personal.consider v s u xs m=false := by
  obtain ⟨h,d,y⟩ := (transmission ..).mp k
  have g := h.2.2.2
  have w : e.move.next=r.b.debtor := g.2.2.1.trans g.1
  rw [←Cession.split_iff] at d
  have b : q.acquired.b.debtor=q.acquired.b.creditor := by
    rw [←d]; simp [Cession.splitAt,w]
  refine ⟨b,?_,?_⟩
  · rw [y];split <;> simp
  intro v s u xs m i
  exact cannot _ _ _ _ _ l n (by simp [i,separate,b])

namespace Tests
open Redress.Nature.Trials (labor date claim)
open Redress.Actors.Work.Tests (offer run)
def merged := {labor with creditor:=labor.debtor}
def self := {claim merged with alternative:=false}
def order := Actor.instruction true false
def same : Job :=
  let r := offer.frame
  {offer with frame:={r with
    principal:={r.principal with creditor:=10}
    proposal:={r.proposal with what:={r.proposal.what with recipient:=10}}
    directions:=[{order with what:={order.what with toWhom:=10}}]}}
theorem gate :
    accepts ⟨.permission,.lastResort⟩ {self with specific:=true} date .money=true ∧
    Personal.question self .lastResort [.law]=false ∧
    Personal.question Personal.service .lastResort [.law]=true ∧
    rule merged false false=.gone ∧ rule merged true false=.retained ∧
    rule merged false true=.retained ∧
    Actor.Frame.assigned same.frame=true ∧ Foreign.must .listed (tender same)=true ∧
    given same=false ∧ compelled same=false ∧ run same=none ∧
    run offer=some (true,true,.outside,none) := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Unity.Work
