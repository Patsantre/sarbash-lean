import Dogma.ForfeitBindingTests
import Dogma.ForfeitFormsTests
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 12500000
namespace Dogma.Forfeit.Law.File




def statutePage (x : Page) : Page :=
  {x with papers:={x.papers with draft:=none,proof:=.established}}

theorem independent (x : Page) (a p) :
    statutePage {x with papers:={x.papers with draft:=a,proof:=p}}=statutePage x := rfl

theorem matched (x k) (h : k ∈ menu x) :
    x.calendar.debt.conduct=.doAct ∧
    (∀ a ∈ debts x, ∀ b ∈ debts x, a.deal=b.deal → a.key=b.key → a=b) ∧
    (0<k.title.chosen.tariff.dailyBps → x.calendar.debt.object=.money x.papers.coin) := by
  obtain ⟨_,⟨_,_,_,_,_,_,c,z,_⟩,_,_,q,_⟩ := (exactMenu ..).mp h
  exact ⟨c,z,fun m => q.resolve_left (Nat.ne_of_gt m)⟩

theorem unaffected (v s p r) (h : s.proof≠Proof.notProved) :
    r ∈ results v s p ↔ r ∈ rawResults v s p := by
  have u : commonFloor v s p=none := by
    cases e : commonFloor v s p with
    | none => rfl
    | some z => exact (h (((certificate ..).mp e).2.1)).elim
  have z (w : Ruling) : resolveForm v s p w=w := by cases w <;> simp [resolveForm,u]
  simp only [results_iff,rawResults_iff,show resolveForm v s p=id from funext z,List.map_id]

namespace Single
open Writing.Trials (sale loan office)
open Forfeit.Trials (taxi money)
open Law.Trials (clause wage)
def fees (v : Writing.Reading) (n : Nat) (ok := true) (s := Proof.notProved) :=
  {invoice (taxi true) with view:=v,papers:=Test.terms n ok .yes s}
def proved (x : Page) := (menu x).map fun k => (k.ground.confirmed,k.ground.quote)

theorem actualFloor :
    proved (fees .citation 100)=[(.no,floor wage)] ∧
    selected (fees .citation 100)=[[100000]] ∧
    selected (fees .author 160 false)=[[100000]] ∧
    selected (fees .author 160 true)=[] ∧
    selected (fees .citation 160 true)=[] ∧
    selected (statutePage (fees .citation 160 true))=[[100000]] ∧
    selected (statutePage (fees .author 160 true))=[[100000]] ∧
    selected (fees .citation 100 true .clash)=[] ∧
    selected (fees .author 40)=[[100000]] ∧ selected (fees .citation 40)=[] ∧
    selected (fees .author 160 true .established)=[[160000]] ∧
    (menu (fees .author 160 true .openForm)).length=4 := by
  repeat' first | apply And.intro | rfl

def withRows (xs : List (Bond × Trigger)) : Page :=
  {saleSheet with papers:={saleSheet.papers with draft:=some {office with subject:=xs}}}
def change (b : Bond) : Page :=
  let x := invoice (taxi true)
  let t := x.incident
  let f := t.file
  {x with calendar:=due b,papers:=agreement b,incident:={t with file:={f with breach:={f.breach with debt:=b}}}}
def goodsRate := {saleSheet with papers:=agreement sale}

theorem sameSubject :
    selected (withRows [(sale,.delay),(loan,.quality)])=[[50000]] ∧
    selected (withRows [(sale,.delay),(sale,.quality)])=[[50000]] ∧
    selected (withRows [(sale,.delay),({sale with debtor:=19},.quality)])=[] ∧
    selected (withRows [({sale with units:=2},.delay),(sale,.delay)])=[] ∧
    selected (withRows [(sale,.delay),(loan,.quality),({loan with units:=3},.delay)])=[] ∧
    selected (withRows [(sale,.delay),({sale with deal:=999,units:=3},.delay)])=[[50000]] ∧
    selected (change {money 1000 with conduct:=.abstain})=[] ∧
    selected (change (money 1000))=[[100000]] ∧
    selected (change {money 1000 with object:=.money 2})=[] ∧
    selected (change {money 1000 with object:=.thing 4})=[] ∧
    selected goodsRate=[] ∧ selected saleSheet=[[50000]] := by
  repeat' first | apply And.intro | rfl
end Single
end Dogma.Forfeit.Law.File
