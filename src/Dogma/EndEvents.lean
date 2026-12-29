import Dogma.EndScope



set_option autoImplicit false
namespace Dogma.EndScope

def contract (k : Key) (n : Nat) (divisibleAct : Bool) : Obligation :=
  ⟨⟨k,k,1,.agreement,10,20,.doAct,.money 1,n⟩,1,divisibleAct,false,.failed⟩

def authority (a : Obligation) (m : Mode) (g : Unilateral.Ground) : Basis :=
  ⟨g,none,a.bond.key,m,true⟩
def event (a : Obligation) (m : Mode) : Event :=
  ⟨a.bond.key,m,⟨12,0⟩,10,true,true,true⟩
def close (a : Obligation) (b : Basis) (s : Segment) (r := Reading.express)
    (v := View.act) (cut := Moment.mk 12 0) :=
  finish v r a [b] (event a b.method) s cut

def lot : Obligation := ⟨⟨7,7,1,.agreement,10,20,.doAct,.thing 5,2⟩,3,true,true,.changed⟩
def single := {lot with divisibleAct:=false}
def rent := contract 7 2 true
def stopLot := authority lot .mutual .agreement
def byAct := authority rent .request .regulation
def byLaw := authority rent .request .statute

theorem unit_of_action :
    close lot stopLot ⟨0,1⟩ = some 1 ∧
    close single stopLot ⟨0,1⟩ = none ∧
    close single stopLot ⟨0,2⟩ = some 0 ∧
    close lot stopLot ⟨0,1⟩ .express .thing = none ∧
    close rent (authority rent .mutual .agreement) ⟨1,2⟩ = some 1 ∧
    close rent (authority rent .mutual .agreement) ⟨1,1⟩ = none ∧
    close lot {stopLot with limitedTo:=some 1} ⟨0,1⟩ = none ∧
    close lot {stopLot with limitedTo:=some 3} ⟨0,1⟩ = some 1 ∧
    close lot {stopLot with address:=8} ⟨0,1⟩ = none ∧
    close lot {stopLot with valid:=false} ⟨0,1⟩ = none ∧
    close lot stopLot ⟨0,1⟩ .express .act ⟨11,9⟩ = none := by
  repeat' first | apply And.intro | rfl

def objective : Event := {event rent .objective with party:=0,acceptedByOther:=false,reached:=false}
def request := {event rent .request with acceptedByOther:=false}

theorem unilateral :
    finish .act .express rent [byAct] request (whole rent) ⟨12,0⟩ = none ∧
    finish .act .referral rent [byAct] request (whole rent) ⟨12,0⟩ = some 0 ∧
    finish .act .express rent [byAct,byLaw] request (whole rent) ⟨12,0⟩ = some 0 ∧
    finish .act .express rent [byLaw] {request with reached:=false} (whole rent) ⟨12,0⟩ = none ∧
    finish .act .express rent [byLaw] {request with party:=4} (whole rent) ⟨12,0⟩ = none ∧
    finish .act .express rent [byLaw] objective (whole rent) ⟨12,0⟩ = none ∧
    finish .act .express rent [authority rent .objective .regulation] objective
      (whole rent) ⟨12,0⟩ = some 0 ∧
    Unilateral.exercise .notAll
      {Unilateral.contract true true false false with lawsAndTerms:=[Unilateral.rule .regulation]}
      [Unilateral.sent] 0 true ⟨5,1⟩ = true := by
  repeat' first | apply And.intro | rfl

namespace Archive

def price (divisor : Nat) := contract 17 120000 (divisor == 1)

def posting (day lo hi div : Nat) :=
  let a := price div
  let s : Segment := ⟨lo,hi⟩
  if inside .act a s then
    let p := if 15 ≤ day then 30000 else 0
    some (settle (a.bond.units-(s.high-s.low)) p)
  else none

theorem posting_iff (day lo hi div : Nat) (z : Account) :
    posting day lo hi div = some z ↔ Portion .act (price div) ⟨lo,hi⟩ ∧
      Balances (120000-(hi-lo)) (if 15 ≤ day then 30000 else 0) z := by
  simp only [posting,← inside_iff,← settle_iff]
  change (if inside .act (price div) ⟨lo,hi⟩ then some (settle (120000-(hi-lo))
    (if 15 ≤ day then 30000 else 0)) else none) = some z ↔ _
  split <;> simp_all

def p251 (day lo hi div : Nat) := (posting day lo hi div).map Account.openAmount

def notices (own delivery day : Nat) : List (Item Unilateral.Notice) :=
  if delivery == 1 || delivery == 2 then
    [{Unilateral.sent with deal:=if own == 1 then 7 else 8,time:=⟨day,0⟩}]
  else []

def ends (cut own right delivery day : Nat) :=
  Unilateral.exercise .notAll (Unilateral.contract true true (right == 1) false)
    (notices own delivery day) 2 true ⟨cut,0⟩

theorem ends_iff (cut own right delivery day : Nat) : ends cut own right delivery day = true ↔
    own = 1 ∧ right = 1 ∧ (delivery = 1 ∨ delivery = 2) ∧ day + 2 ≤ cut := by
  by_cases o : own = 1 <;> by_cases r : right = 1 <;>
    by_cases d : delivery = 1 ∨ delivery = 2 <;>
    simp [ends,notices,Unilateral.exercise,Unilateral.contract,o,r,d,Unilateral.has,
      Unilateral.grounds,Unilateral.rule,Unilateral.matchesParty,Unilateral.unconstrained,
      Unilateral.asBusiness,Unilateral.ordinary,Unilateral.sent,Unilateral.required,
      Unilateral.matures,Moment.through_iff,List.isEmpty] <;> omega

def related (a : Obligation) (cut own right delivery day : Nat) :=
  if a.bond.deal == 7 && ends cut own right delivery day then 0 else a.bond.units
def p252 := related (price 1)

theorem other_deal (a : Obligation) (h : a.bond.deal ≠ 7) (cut own right delivery day : Nat) :
    related a cut own right delivery day = a.bond.units := by simp [related,h]

theorem archive :
    p251 12 0 40000 1 = some 80000 ∧ p251 15 0 40000 1 = some 50000 ∧
    p251 12 40000 40000 1 = some 120000 ∧ p251 12 40001 40000 1 = none ∧
    p251 12 0 120001 1 = none ∧ p251 12 0 40000 0 = none ∧
    posting 15 0 120000 0 = some (settle 0 30000) ∧
    ends 12 1 1 1 11 = false ∧ ends 13 1 1 1 11 = true ∧
    ends 13 1 1 0 11 = false ∧ ends 13 1 1 2 11 = true ∧
    ends 13 0 1 1 11 = false ∧ ends 13 1 0 1 11 = false ∧
    related rent 13 1 1 1 11 = 0 ∧ p252 13 1 1 1 11 = 120000 := by
  repeat' first | apply And.intro | rfl

end Archive
end Dogma.EndScope
