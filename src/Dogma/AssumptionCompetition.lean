import Dogma.AssumptionCost
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace Dogma.Assumption.Cost
open Life Life.Ledger Revision Integrated Mixed Compare.D Cession.Public



theorem one_amount (n x y k u v : Nat) (g : E.Grounds) (py : 0 < y) (pu : 0 < u)
    (le : y ≤ x) (le' : u ≤ x) (cap : x ≤ n)
    (a : question n x y g = .ok (.title ⟨3,move y,3,2,k,0⟩ .missingTerm))
    (b : question n x u g = .ok (.title ⟨3,move u,3,2,v,0⟩ .missingTerm)) :
    y = u ∧ k = v := by
  obtain ⟨⟨ha,_⟩,rfl⟩ := (title_iff n x y k g py le cap).mp a
  obtain ⟨⟨hb,_⟩,rfl⟩ := (title_iff n x u v g pu le' cap).mp b
  have h := (E.Transition.forD.inj (ha.symm.trans hb)).1
  exact ⟨h,h⟩

def actual (why : E.Transition) (y := 40) (pr : Option Path := none) :=
  question 100 40 y {transfer:=why,priority:=pr}
def claim (y : Nat) : Claim := ⟨3,move y,3,2,y,0⟩

theorem readings :
    actual (.forD 40 false) = .ok (.title (claim 40) .missingTerm) ∧
    actual (.forD 25 false) 25 = .ok (.title (claim 25) .missingTerm) ∧
    actual .open = .ok (.conditional (claim 40) .unknown) ∧
    actual .byAgreement = .ok (.conditional (claim 40) .excluded) ∧
    actual .byNature = .ok (.conditional (claim 40) .excluded) ∧
    actual (.forD 25 false) = .ok (.conditional (claim 40) .otherTerms) ∧
    actual (.forD 40 false) 40 (some .equalPair) = .ok (.conditional (claim 40) .displaced) ∧
    (nBook 100 40).remaining = 60 ∧ (nBook 100 110).excess = 10 := by
  repeat' first | apply And.intro | rfl

def challenge (q : Path) (g : E.Grounds) := publicEntry (specimen (caseN 100 100) g q)
def splitFair : E.Grounds := {shares:=.equal,transfer:=.byAgreement}
def compete : E.Grounds := {shares:=.equal,transfer:=.forD 100 true}
def full : Claim := ⟨3,.incomingRight 100 true,3,2,100,0⟩
def half : Claim := ⟨3,.equalPair,3,2,50,0⟩
theorem competition :
    challenge .equalPair splitFair = .ok (.title half .missingTerm) ∧
    challenge full.path splitFair = .ok (.conditional full .excluded) ∧
    challenge .equalPair compete = .ok (.title half .missingTerm) ∧
    challenge full.path compete = .ok (.title full .missingTerm) ∧
    challenge .equalPair {compete with priority:=some full.path} =
      .ok (.conditional half .displaced) ∧
    challenge full.path {compete with priority:=some .equalPair} =
      .ok (.conditional full .displaced) ∧
    full.limit + half.limit > (nBook 100 100).credited := by
  repeat' first | apply And.intro | rfl | decide

def paidBack (r : Nat) :=
  publicEntry (specimen (withN 100 40 r) {transfer:=.forD 40 false} (move 40))
theorem remainder :
    paidBack 10 = .ok (.title {claim 40 with recovered:=10} .missingTerm) ∧
    ({claim 40 with recovered:=10} : Claim).due = 30 ∧
    paidBack 40 = .ok (.title {claim 40 with recovered:=40} .satisfied) ∧
    (paidBack 41).toOption=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Cost
