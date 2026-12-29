import Dogma.GuaranteeMonthly
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 14000
namespace Dogma.Guarantee.Autonomy.Monthly.Tests
def clause (ks : List Key) : Certificate.Paper :=
  ⟨{bankDoc with requiredFacts:=ks,relatedAgreements:=[7,8]},none⟩
def due : Moment := ⟨14,2⟩
def first : Item Delivery := ⟨51,8,⟨6,1⟩,⟨1,2,3,.money 1,10⟩⟩
def second : Item Delivery := ⟨52,8,due,⟨2,2,3,.money 1,10⟩⟩
def bundle : Item Delivery := ⟨53,7,due,⟨6,1,2,.thing 91,1⟩⟩

def answer (ks : List Key) (xs : List (Item Delivery)) (t : Moment := ⟨15,1⟩) :=
  decision bank.parties (clause ks) [Issuance.sealed (clause ks)] due t (first::xs)

theorem rightSide :
    answer [] []=some (10,true,[(false,400)]) ∧
    answer [] [second]=some (0,true,[(false,400)]) ∧
    answer [] [{second with what:={second.what with forKey:=1}}]=some (10,true,[(false,400)]) ∧
    answer [] [{second with what:={second.what with recipient:=1}}]=some (10,true,[(false,400)]) ∧
    answer [12] [second]=some (0,true,[(false,400)]) ∧
    answer [12] [{second with time:=⟨14,3⟩}]=some (0,true,[(true,0)]) ∧
    answer [12] [{second with what:={second.what with units:=8}}]=some (2,true,[(true,0)]) ∧
    answer [12] [first]=none := by
  repeat' first | apply And.intro | rfl

theorem plansAt :
    answer [] []=some (10,true,[(false,400)]) ∧
    answer [11] []=some (10,true,[(true,0)]) ∧
    answer [11] [bundle] ⟨14,1⟩=some (10,true,[(false,400),(true,0)]) ∧
    answer [11] [bundle]=some (10,true,[(false,400)]) ∧
    answer [11] [{bundle with time:=⟨14,3⟩}]=some (10,true,[(true,0)]) ∧
    answer [11] [{bundle with what:={bundle.what with giver:=3}}]=some (10,true,[(true,0)]) ∧
    answer [11,12] [bundle]=some (10,true,[(true,0)]) ∧
    decision bank.parties (clause [11]) [Issuance.sealed (clause [])] due due []=none ∧
    decision ⟨2,3,1⟩ (clause []) [Issuance.sealed (clause [])] due due []=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Autonomy.Monthly.Tests
