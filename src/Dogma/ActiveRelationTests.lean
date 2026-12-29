import Dogma.ActiveRelationStay
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Plural.Active.Relation.Tests
open Trials Balance

def offer {α : Type} (xs : List Person) (v : Evidence) (proof : α) : Objection α :=
  ⟨19,17,⟨10,6⟩,⟨ask21 4,10,⟨base.debt.file,10,xs,v,proof⟩⟩⟩

def assertAt (v : Evidence) (xs : List Person) (proof : Defence.Pleading.Basis) :=
  weigh merits base (ask21 4) (offer xs v proof) (day 10)

theorem distinction :
    assertAt .yes [20] (.invalid .yes)=some .excluded ∧
    assertAt .yes [20] (.additional 37 .unknown)=some .excluded ∧
    assertAt .yes [20] (.additional 37 .yes)=some .excluded ∧
    assertAt .unknown [20] (.invalid .yes)=some .missingParty ∧
    assertAt .no [20] (.invalid .yes)=some .missingParty ∧
    assertAt .conflict [20] (.invalid .yes)=some .inconsistent ∧
    assertAt .yes [20,21] (.invalid .unknown)=some (.assess .unknown) ∧
    assertAt .yes [20,21] (.invalid .yes)=some (.assess .yes) ∧
    assertAt .unknown [21] (.invalid .no)=some (.assess .no) ∧
    assertAt .yes [20,21] (.deception 11 .yes)=some (.assess .no) ∧
    assertAt .yes [20,21] (.deception 10 .yes)=some (.assess .yes) ∧
    assertAt .yes [20,22] (.invalid .yes)=none ∧
    assertAt .yes [20,20] (.invalid .yes)=none := by
  repeat' first | apply And.intro | rfl

def postponement (xs : List Person) (v := Evidence.yes) (u : Moment := ⟨12,0⟩) :=
  offer xs .yes (Promise.mk ⟨4,1⟩ u v)

def received (r : Objection Promise) (a := base) :=
  weigh excused a (ask21 4) r (day 10)

theorem time :
    received (postponement [20])=some .excluded ∧
    received (postponement [20,21])=some (.assess .yes) ∧
    received (postponement [20,21] .unknown)=some (.assess .unknown) ∧
    received (postponement [20,21] .no)=some (.assess .no) ∧
    received (postponement [20,21] .yes ⟨10,4⟩)=some (.assess .no) ∧
    received (postponement [20,21] .yes ⟨10,5⟩)=some (.assess .yes) ∧
    received (postponement [20,21]) {base with accelerated:=some ⟨10,4⟩}=some (.assess .no) ∧
    received (postponement [20,21]) {base with accelerated:=some ⟨10,5⟩}=some (.assess .yes) ∧
    received {postponement [20] with time:=⟨10,4⟩}=none ∧
    received {postponement [20] with time:=⟨10,10⟩}=none ∧
    received {postponement [20] with uid:=2}=none ∧
    received {postponement [20] with what:={(postponement [20]).what with author:=11}}=none ∧
    received {postponement [20] with what:={(postponement [20]).what with against:=ask20 4}}=none := by
  repeat' first | apply And.intro | rfl

def ask (a : FileAt) (xs : List Wire) (u := Effect.fixed) :=
  check u .all a ⟨[ask20 3],xs⟩ (day 10) 21
def paymentTo21 := [wire 3 21 100 10 5]
def left := addStay base (postponement [20]).what.relation
def all := addStay base (postponement [20,21]).what.relation

theorem payment :
    live left 10 (day 10) (ask21 4)=true ∧ live all 10 (day 10) (ask21 4)=false ∧
    ask base []=some (.ready 100 false (.only 20)) ∧
    ask left []=some (.ready 100 false .choice) ∧ ask all []=some (.deferred 100) ∧
    ask base paymentTo21=some (.ready 100 false (.only 20)) ∧
    ask left paymentTo21=some .closed ∧
    ask base paymentTo21 .acceptance=some .closed ∧ ask left paymentTo21 .acceptance=some .closed := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Active.Relation.Tests
