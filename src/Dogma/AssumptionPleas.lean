import Dogma.AssumptionDefence
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace Dogma.Assumption.Defence.Tests
open Obligations.DebtAssumption

def file (cl : Clause := .release) (amount := 100) (due := 1) : Defence.File :=
  let a := Trials.pact .creditorAndIncoming none true cl
  {agreement:=a,facts:=Trials.gathered a 2,
   debt:={contract:=17,claim:=⟨21,6,1,8,amount,true,.ordinary⟩,
          exercise:={maturity:=.fixed ⟨due,due,Nat.le_refl _⟩},time:=⟨0,0⟩,through:=⟨10,0⟩}}
def objection (b : Basis Person) (day : Nat) (key := 21) :=
  (file .release).canInvoke 7 ⟨17,key,1,⟨day,0⟩,b⟩ ⟨4,0⟩ ⟨4,0⟩
def useClaim (holder value n : Nat) (effect := true) (who := 7) (cl := Clause.release) :=
  (file cl).setoff who ⟨22,1,holder,8,value,true,.ordinary⟩ n effect ⟨4,0⟩ ⟨4,0⟩

def compare (x day owner : Nat) : Option (List Nat) := do
  let b := if x=0 then Basis.individual 6 else if x=1 then .unpaidForAssumption else .common
  let .ok fits := objection b day | none
  let .ok r := useClaim owner 80 70 | none
  return [fits.toNat,r.principalLeft,r.counterLeft]

def invoice (sent : Nat) (claim := 21) : PriceEvidence Key Person Nat Nat :=
  {contract:=17,debt:=claim,currency:=8,exchange:=⟨1,6,100,1,by decide,by decide,id,id⟩,
   terms:={deadline:=fun who => if who == .customer then .agreed (.fixed ⟨3,3,by decide⟩)
          else .agreed (.fixed ⟨1,1,by decide⟩)},
   delivered:=[⟨claim,12,⟨1,0⟩,sent⟩]}
def age (f : Defence.File) (pleas : List (LimitationPlea Key Person)) : Defence.File :=
  {f with pleas,debt:={f.debt with exercise:={f.debt.exercise with firstDayTimeBarred:=some 5}}}

def price (n : Nat) (plead : Bool) (raiseLimit := false) (claim:=21) (special:=false) :=
  let f := age (file .release 100 3) (if raiseLimit then [⟨21,1,7,⟨5,0⟩⟩] else [])
  let e := invoice n claim
  let t := {e.terms with courtWithoutOwnPerformance:=fun side => special && side == .provider}
  (f.priceClaims {e with terms:=t} ⟨6,0⟩ ⟨10,0⟩ plead).toOption.map
    fun a => (a.remaining,a.againstOriginal,a.againstIncoming)

theorem actions :
    objection (.individual 6) 1 = .ok true ∧ objection (.individual 6) 2 = .ok false ∧
    objection .common 2 = .ok true ∧ objection .common 2 22 = .ok false ∧
    objection .common 5 = .ok false ∧
    useClaim 6 30 30 = .ok ⟨.belongsToAnother,100,30⟩ ∧
    useClaim 7 30 30 = .ok ⟨.ownClaim,70,0⟩ ∧
    useClaim 7 30 30 false = .ok ⟨.ownClaim,100,30⟩ ∧
    useClaim 6 30 30 true 6 = .ok ⟨.notADebtor,100,30⟩ ∧
    useClaim 6 30 30 true 6 .ordinary = .ok ⟨.ownClaim,70,0⟩ ∧
    useClaim 6 30 30 true 7 .ordinary = .ok ⟨.belongsToAnother,100,30⟩ := by
  repeat' first | apply And.intro | rfl

theorem shortage :
    price 60 true = some (100,none,some ⟨7,1,.perform 60⟩) ∧
    price 60 false = some (100,none,some ⟨7,1,.perform 60⟩) ∧
    price 60 false false 21 true = some (100,none,some ⟨7,1,.perform 100⟩) ∧
    price 60 true false 21 true = some (100,none,some ⟨7,1,.perform 60⟩) ∧
    price 100 true = some (100,none,some ⟨7,1,.perform 100⟩) ∧
    price 100 true true = some (100,none,none) ∧
    price 60 true true = some (100,none,none) ∧
    price 60 true false 22 = none := by
  repeat' first | apply And.intro | rfl


theorem overlap (overdue suspension missing : Nat)
    (h : suspension ≤ overdue) (j : missing ≤ overdue) :
    let openAmount := overdue - max suspension missing
    (∀ n, n ≤ openAmount ↔ n + suspension ≤ overdue ∧ n + missing ≤ overdue) ∧
    openAmount + max suspension missing = overdue := by
  dsimp only
  constructor
  · intro n; omega
  · omega

theorem decline :
    Trials.partyRole Trials.two [7]=false ∧
    Trials.atSix (Trials.letter 5) .missing = .void ∧
    Trials.decline 1 4 = some (.solidary,true) ∧
    useClaim 6 30 30 true 6 .ordinary = .ok ⟨.ownClaim,70,0⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Defence.Tests
