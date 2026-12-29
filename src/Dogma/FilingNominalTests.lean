import Dogma.FilingNominalResult
import Dogma.OptionalFilingTests

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
namespace Dogma.Optional.Filing.Nominal.Tests
open Alternative Time


def service : Act := ⟨.doAct,.work 6,1⟩
def money (n : Nat) : Act := ⟨.doAct,.money 1,n⟩
def pairOf (m : Act) (n : Nat) : Pair := ⟨m,money n,1⟩
def termsOf (z : Pair) : Text :=
  ⟨⟨71,63,1,2,⟨1,0⟩,⟨5,0⟩,[z.principal,z.backup],none,.agreement⟩,.hierarchy z,false⟩
def by20 : Instalments.Policy :=
  ⟨true,false,false,[⟨.terms,71,some 5,some 20⟩],.citation,.ordinary⟩
def base (z : Pair) (t : Moment) (h : History) : File :=
  ⟨⟨termsOf z,z,t,h⟩,by20,none⟩
def choose (n : Nat) : Step := ⟨11,63,⟨5,0⟩,⟨71,1,2,money n,none⟩⟩
def actor (s : Step) (p : Person) := {s with what := {s.what with actor := p}}
def receipt (n : Nat) : Step := ⟨13,63,⟨5,1⟩,⟨71,2,1,money n,some 12⟩⟩
def give (n q : Nat) (a : Option Step) : Tender :=
  ⟨choose n,⟨12,63,⟨5,0⟩,⟨71,1,2,.money 1,q⟩⟩,true,a⟩
def sent (z : Pair) (t : Moment) (b : Tender) := base z t {blank with tender := some b}

def same := pairOf (money 100) 40
def issued (n : Nat) := {receipt n with time:=⟨5,0⟩}
def instant (e : Step) := sent same ⟨5,0⟩ (give 40 20 (some e))
def now := instant (issued 40)
def later := sent same ⟨5,1⟩ (give 40 20 (some (receipt 40)))
def before := sent same ⟨5,0⟩ (give 40 20 none)
def onWork := sent (pairOf service 40) ⟨5,0⟩ (give 40 20 (some (issued 40)))
def paid : Finding := ⟨1,some .yes,.yes,true,settle 40 20,none⟩
def result (r : Rule) (f : File) := check r f (choose 40)

theorem both (r : Rule) :
    evaluate r now=none ∧ evaluate r later=none ∧
    result r now=some paid ∧ result r later=some paid ∧ result r onWork=some paid ∧
    (result r before).map Finding.duty=some .yes ∧
    (result r before).map Finding.receivedPart=some false ∧
    (result r before).map (fun a => a.balance.openAmount)=some 40 ∧
    (result r now).map (fun a => (a.balance.credited,a.balance.openAmount))=some (20,20) := by
  cases r <;> repeat' first | apply And.intro | rfl

theorem holder (r : Rule) :
    hasChoice now 1=some true ∧ hasChoice now 2=some false ∧
    canStart r now (choose 40)=some .yes ∧ canStart r now (actor (choose 40) 2)=none ∧
    canStart r (base same ⟨5,0⟩ blank) (actor (choose 40) 2)=some .no ∧
    canStart r (base same ⟨5,0⟩ blank) (choose 40)=some .yes := by
  cases r <;> repeat' first | apply And.intro | rfl

theorem conflicts (r : Rule) :
    result r (instant (issued 39))=none ∧
    result r (instant {(issued 40) with uid:=12})=none ∧
    result r {now with statement:=some (choose 40)}=none ∧
    (result r (instant {(issued 40) with what:={(issued 40).what with responseTo:=some 88}})).map
      Finding.receivedPart=some false ∧
    (result r (instant {(issued 40) with what:={(issued 40).what with actor:=3}})).map
      Finding.receivedPart=some false := by
  cases r <;> repeat' first | apply And.intro | rfl

end Dogma.Optional.Filing.Nominal.Tests
