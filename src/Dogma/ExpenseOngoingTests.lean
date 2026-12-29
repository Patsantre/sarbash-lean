import Dogma.ExpenseOngoing
import Dogma.AdvanceCommonTests

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 13000000
namespace Dogma.Cession.Cost.Advance.Ongoing

theorem cap (d h q) : ask d h q=some true ↔
    World.InOrder h q.slot q.time ∧
    PartiesFor (facts h.file).event.move (facts h.file).unit q.ask ∧ 0<q.ask.units ∧
    ∃ n, base d h q=some n ∧
      received (facts h.file) (World.item h q.slot).key q.time h.file.log+q.ask.units ≤ n := by
  simp only [ask_iff,Permit,Grounds,base,←amount_iff,← received_iff]
  constructor
  · rintro ⟨ok,n,p,a,b,k,rfl,g⟩
    exact ⟨ok,a,b,n,p,g⟩
  · rintro ⟨ok,a,b,n,p,g⟩
    exact ⟨ok,n,p,a,b,_,rfl,g⟩

namespace Tests
open Dogma.Cession.Trials (m)
open Dogma.Cession.Bank.Price.Test (menu company charge)
open Dogma.Cession.Bank.Tests (booking)
open Dogma.Cession.Cost.Advance.Tests (letter mail)
def sign : Moment := ⟨8,4⟩
def callAt : Moment := ⟨8,7⟩
def paid : Moment := ⟨8,8⟩
def spent : Moment := ⟨9,2⟩
def finishAt : Moment := ⟨10,1⟩
def dossier (stamp : Moment) (rate : Nat) (xs : Journal) : File :=
  ⟨{company with proposal := ⟨51,stamp,menu rate,true,true⟩},spent,
    some ⟨booking,menu 82,charge 82⟩,mail,xs,false⟩
def bill (ps : List Person) (n : Nat) (s : Stage := .advance) : Ask :=
  ⟨s,2,ps,1,n,.solidary⟩

def service : Line := {mail with start:=⟨4,9⟩}
def notice := letter 61 callAt 81 (bill [3,6] 5)
def repaid (p n : Nat) : Row :=
  ⟨62,17,paid,⟨m,81,.receipt ⟨11,p,2,.money 1,n⟩⟩⟩
def scene (xs : Journal) (l : Line := service) : World :=
  ⟨.spending,{dossier sign 72 xs with other:=l}⟩
def one := scene [notice,repaid 3 5]
def q : Question := ⟨.proposal,.other,callAt,bill [3,6] 5⟩
def due (n : Nat) (ps := [3,6]) : Question := ⟨.proposal,.other,⟨9,6⟩,bill ps n .incurred⟩
def summary (h : World) (x : Question) :=
  (resolve .extra h x).map fun z => (z.base,z.offset,z.openSum,z.excess)
def trivial := {service with quote:=service.quote.map (fun (e : Quote) =>
  {e with amount:={e.amount with significant:=false}})}
def foreign := {service with proof:=service.proof.map (fun (e : Bill) => {e with caused:=false})}
def minimal := scene []

theorem origins :
    World.question minimal q=some false ∧ World.question minimal (due 7)=some false ∧
    ask .extra minimal q=some true ∧ ask .extra minimal (due 7)=some true ∧
    ask .extra {minimal with limit:=.instruction} q=some false ∧
    ask .extra {minimal with limit:=.instruction} (due 7)=some true ∧
    ask .extra (scene [] trivial) q=some false ∧
    ask .extra (scene [] trivial) (due 7)=some true ∧
    ask .extra (scene [] foreign) (due 7)=some false ∧
    ask .extra (scene [] {service with spent:=m.date}) (due 7)=some false ∧
    ask .extra minimal {q with reading:=.paragraph}=some false := by
  repeat' first | apply And.intro | rfl

theorem money :
    summary one q=some (5,0,5,0) ∧ summary one (due 2)=some (7,5,2,0) ∧
    summary (scene [repaid 6 5]) (due 2)=some (7,5,2,0) ∧
    summary (scene [repaid 2 5]) (due 2)=some (7,0,7,0) ∧
    summary (scene [repaid 6 8]) (due 2)=some (7,7,0,1) ∧
    filed .extra one q paid notice=true ∧ filed .extra minimal q paid notice=false ∧
    consistentAnswers .extra one [(q,true),(due 2 [3],true),(due 2 [6],true),
      (due 3,false)]=true ∧
    consistentAnswers .whole one [(q,true),(due 2 [6],true)]=false := by
  repeat' first | apply And.intro | rfl

theorem two (n : Nat) : ask .extra one (due n)=some true ↔ 0<n ∧ n≤2 := by
  rw [cap]
  have well : World.InOrder one .other (⟨9,6⟩) := (World.valid_iff ..).mp rfl
  have pp : PartiesFor (facts one.file).event.move (facts one.file).unit (due n).ask := by
    refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
    · change [3,6] ≠ ([] : List Nat)
      simp
    · change Many.Distinct ([3,6] : List Nat)
      rw [←Many.distinct_iff]
      rfl
    · change ∀ p ∈ ([3,6] : List Nat), p=3 ∨ p=6
      simp
  have eq : base .extra one (due n)=some 7 := rfl
  have paid5 : received (facts one.file) (World.item one (due n).slot).key (due n).time
      one.file.log = 5 := rfl
  simp only [pp,true_and,eq,Option.some.injEq,paid5]
  change (_ ∧ 0<n ∧ ∃ m, 7=m ∧ 5+n≤m) ↔ 0<n ∧ n≤2
  constructor
  · rintro ⟨_,a,_,rfl,b⟩
    exact ⟨a,by omega⟩
  · rintro ⟨a,b⟩
    exact ⟨well,a,7,rfl,by omega⟩
end Tests
end Dogma.Cession.Cost.Advance.Ongoing
