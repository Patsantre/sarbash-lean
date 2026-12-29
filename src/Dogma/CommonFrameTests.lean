import Dogma.CommonShop
set_option autoImplicit false
set_option maxRecDepth 5000
namespace Dogma.CommonFrame.Tests

def plural (g : Ground) (o : Object) (m : Mode) : Relation :=
  ⟨⟨⟨⟨1,[2]⟩,⟨3,[4]⟩,.another⟩,17,31,81,g,o,100⟩,m⟩

theorem every (g : Ground) (o : Object) (m : Mode) :
    Plural.Frame (plural g o m).file ∧
    describes (plural g o m) ⟨4,2,m,o,100⟩=true ∧
    describes (plural g o m) ⟨1,2,m,o,100⟩=false ∧
    describes (plural g o m) ⟨4,5,m,o,100⟩=false ∧
    (Plural.defaultPart (plural g o m).file .holders 4).bind Plural.Ratio.integer=some 50 := by
  have d : describes (plural g o m) ⟨4,2,m,o,100⟩=true := by
    apply (describes_iff ..).mpr
    exact ⟨(Plural.frame_iff _).mp rfl,by simp [plural,Parties.Side.ids],
      by simp [plural,Parties.Side.ids],rfl,rfl,rfl⟩
  refine ⟨((describes_iff ..).mp d).1,d,?_,?_,?_⟩
  · simp [← Bool.not_eq_true,describes_iff,Describes,plural,Parties.Side.ids]
  · simp [← Bool.not_eq_true,describes_iff,Describes,plural,Parties.Side.ids]
  · change (Plural.defaultPart (plural .agreement (.money 1) .doAct).file .holders 4).bind Plural.Ratio.integer=some 50
    decide

def debt (g : Ground) : Relation :=
  ⟨⟨⟨⟨1,[]⟩,⟨3,[]⟩,.another⟩,17,31,81,g,.money 9,100⟩,.doAct⟩
def filed : Demand := ⟨3,1,.doAct,.money 9,100⟩
def event (d p n : Nat) : Quality.Event :=
  ⟨⟨23,31,⟨d,1⟩,⟨17,1,3,.money 9,n⟩⟩,p,false⟩
def pay (g : Ground) (d p n : Nat) :=
  offer (debt g) filed .together [⟨.law,7⟩] ⟨10,12⟩ (event d p n)

theorem paidWhere (g : Ground) :
    pay g 12 7 100=true ∧ pay g 13 7 100=false ∧ pay g 9 7 100=false ∧
    pay g 12 8 100=false ∧ pay g 12 7 99=false ∧
    pay g 10 7 100=true ∧ (event 10 7 100).received=false := by
  repeat' first | apply And.intro | rfl

def terms : Shop.Terms := ⟨17,31,81,1,3,7,4,10,12⟩
def opened (who street day : Nat) : Item Shop.Opening :=
  ⟨4,555,⟨day,2⟩,⟨who,street,4⟩⟩
def test (g : Ground) (acts : List (Item Shop.Opening)) (complete := true) (t := 13) :=
  restraint (based (store terms) g) (Shop.restraint terms).answer (district ⟨terms,t,complete,acts⟩)

theorem keptWhere (g : Ground) :
    test g [opened 1 7 12]=some .violation ∧ test g [opened 1 7 13]=some .completed ∧
    test g [opened 2 7 12]=some .completed ∧ test g [opened 1 8 12]=some .completed ∧
    test g [] false=some .incompleteData ∧ test g []=some .completed ∧
    test g [] true 11=some .stillRunning ∧ test g [] true 9=some .upcoming ∧
    test g [opened 1 7 12] false=some .violation ∧
    test g [opened 1 7 12,opened 1 8 13]=none := by
  repeat' first | apply And.intro | rfl

theorem badPair :
    ¬∃ x, describes (store {terms with operator:=3}) x=true := by
  rw [exists_iff,←Plural.frame_iff]
  decide

theorem noUniversalReceipt : ¬ ∀ (g : Ground) d p n, pay g d p n=true →
    (event d p n).received=true := by
  intro h
  have k := h .enrichment 12 7 100 (paidWhere _).1
  contradiction

end Dogma.CommonFrame.Tests
