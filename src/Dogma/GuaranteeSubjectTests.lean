import Dogma.GuaranteeSubject
import Dogma.GuaranteeAssigneeTests
import Dogma.GuaranteeSettleTests
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 18000
namespace Dogma.Guarantee.Assignee
open Guarantee.Call Guarantee.Review Guarantee.Ledger

def goods (c : File) (x : Inquiry) (f : Request) (e : Item Payment) (t : Moment)
    (m : Aspect → Bool) (l : Recourse.Allocation) (u : Bool) :=
  if x.base=c.issued ∧ continuing c f e=true ∧ authentic c x f e=true then
    (Unified.summary (current c x e) f e t m l u).map (fun z => (beneficiary c e,z))
  else none

theorem follows (c x f e t m l u p z) : goods c x f e t m l u=some (p,z) ↔
    x.base=c.issued ∧ continuing c f e=true ∧ authentic c x f e=true ∧ beneficiary c e=p ∧
    Unified.summary (current c x e) f e t m l u=some z := by
  unfold goods
  split
  · next h => simp [h.1,h.2.1,h.2.2,Option.map_eq_some',current,and_comm,and_assoc,and_left_comm]
  · next h => exact iff_of_false (by intro g;cases g) (fun g => h ⟨g.1,g.2.1,g.2.2.1⟩)

theorem liable (c x f e t m l u p z)
    (h : goods c x f e t m l u=some (p,z)) :
    e.what.beneficiary=p ∧ f.main.fromParty=p ∧ e.what.asset=c.issued.object ∧
    z.subject=c.issued.object ∧ z.received=e.what.units ∧
    z.settlement=Unified.covered l u c.issued.object e.what.units := by
  obtain ⟨_,_,_,rfl,d⟩ := (follows ..).mp h
  obtain ⟨_,g,_,rfl⟩ := (Unified.summary_iff ..).mp d
  obtain ⟨_,_,k,_,_,_,_,_,_,_,_,b,v,_⟩ := g
  exact ⟨b,((form_iff ..).mp k).2.1,v,v,rfl,congrArg (fun a => Unified.covered l u a e.what.units) v⟩

namespace Tests
open Unified (summary withInspection)
def swap (a : Asset) (e : Item Payment) := {e with what:={e.what with asset:=a}}
def asGoods (a : Asset) :=
  let g := {bank with object:=a}
  {case1 with issued:=g,provided:=some (edition g .withConsent)}
def after (a : Asset) (q : Person) (u := false) :=
  goods (asGoods a) {control with base:=(asGoods a).issued} {pack 4 with subject:=a}
    (swap a (posted q)) cut (fun _ => true) .silent u

theorem beneficiaryTest :
    after (.bonds 1) 4=some (4,⟨.bonds 1,100,0,0,.adaptation⟩) ∧
    after (.bonds 1) 1=none ∧
    after (.bonds 1) 4 true=some (4,⟨.bonds 1,100,0,0,.inKind (.bonds 1) 100⟩) ∧
    after (.money 1) 4=some (4,⟨.money 1,100,0,0,.amount 1 100⟩) ∧
    settle (asGoods (.bonds 1)) {control with base:=(asGoods (.bonds 1)).issued}
      {pack 4 with subject:=.bonds 1} (swap (.bonds 1) (posted 4)) cut=none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Guarantee.Assignee

namespace Dogma.Guarantee.Settlement.Trial
open Guarantee.Call Guarantee.Review Guarantee.Ledger
open Assignee.Tests (swap)
def instrument (a : Asset) (l := Recourse.Allocation.silent) (u := false)
    (e := Recourse.order) (m : Aspect → Bool := fun _ => true) :=
  deliveries (main constant a) {amended with subject:=a} (swap a e) Recourse.time silent m l u

def withBonds :=
  {Unified.audit with base:={bank with object:=.bonds 1},stamps:=[old,Unified.eight]}
def form := {Unified.record (some true) false with subject:=.bonds 1}

theorem distinct :
    Unified.fullFile withBonds form=true ∧
    Unified.withInspection withBonds form (swap (.bonds 1) Recourse.order) Recourse.time=none ∧
    Unified.summary withBonds form (swap (.bonds 1) Recourse.order) Recourse.time
      (fun _ => true) .silent false=some ⟨.bonds 1,100,0,0,.adaptation⟩ ∧
    Unified.summary withBonds form (swap (.bonds 2) Recourse.order) Recourse.time
      (fun _ => true) .silent false=none ∧
    instrument (.shares 1) .silent true=some ⟨.shares 1,100,0,0,.inKind (.shares 1) 100⟩ ∧
    instrument (.shares 1) .silent true Recourse.order (· != .interest)=
      some ⟨.shares 1,100,0,0,.inKind (.shares 1) 100⟩ ∧
    instrument (.shares 1) .silent true Recourse.order (· != .supply)=none ∧
    instrument (.genericGoods 1) .credit false=some ⟨.genericGoods 1,100,0,0,.adaptation⟩ ∧
    instrument (.bonds 1) .insurance true=some ⟨.bonds 1,100,0,0,.excluded⟩ ∧
    instrument (.money 2) .silent false partialPay=some ⟨.money 2,40,60,60,.amount 2 40⟩ ∧
    instrument (.money 2) .insurance false partialPay=some ⟨.money 2,40,60,60,.excluded⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Settlement.Trial
