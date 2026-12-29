import Dogma.BoundChoice

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
namespace Dogma.Alternative

def cookies (i : Nat) : Act := ⟨.doAct,.thing i,1⟩
def bake : Case :=
  {debt:=17,deal:=17,d:=10,k:=20,fromTime:=⟨1,0⟩,deadline:=⟨8,3⟩,
   acts:=[cookies 7,cookies 8],grantTo:=none}
def contract (t : To) := {bake with grantTo:=some ⟨.contract,t⟩}
def asked : Case := {bake with grantTo:=some ⟨.otherAct,.creditor⟩}
def work : Act := ⟨.doAct,.work 7,1⟩
def sum : Act := ⟨.doAct,.money 1,100⟩
def orderWork := {bake with acts:=[work,sum]}
def many := {bake with acts:=[cookies 7,cookies 8,cookies 9,cookies 10,cookies 11]}
def refrain : Act := ⟨.abstain,.shop 1 5,1⟩

def oral (id byPerson receiver : Nat) (act : Act) (d k : Nat) : Event :=
  ⟨id,17,⟨d,k⟩,⟨17,byPerson,act,.oral receiver false⟩⟩
def letter (id p q : Nat) (x : Act) (s : Moment) (r : Option Moment)
    (v := Counting.reached) : Event :=
  ⟨id,17,(if v == .sent then s else r.getD s),⟨17,p,x,.written ⟨q,false,s,r⟩⟩⟩
def hand (id i d k : Nat) : Event :=
  ⟨id,17,⟨d,k⟩,⟨17,10,cookies i,.conduct ⟨17,10,20,.thing i,1⟩⟩⟩
def cut : Moment := ⟨8,8⟩
def act7 (k : Nat) := oral 1 10 20 (cookies 7) 8 k
def act8 := oral 2 20 10 (cookies 8) 8 5
def packet (k : Nat) (v := Counting.reached) :=
  letter 1 10 20 (cookies 7) ⟨8,1⟩ (some ⟨8,k⟩) v

theorem initial_cases :
    holder .citation bake = 10 ∧ holder .citation asked = 20 ∧ holder .short asked = 10 ∧
    holder .citation (contract (.outsider 30)) = 30 ∧
    (contract (.outsider 10)).suitable = false ∧
    (owes (contract (.outsider 30)) (cookies 7)).creditor = 20 ∧
    choice orderWork 1 [work] = true ∧ choice orderWork 1 [sum] = true ∧
    choice orderWork 1 [work,sum] = false ∧
    choice many 2 [cookies 7,cookies 11] = true ∧ choice many 1 [cookies 7,cookies 11] = false ∧
    choice many 2 [cookies 7] = false ∧ choice many 2 [cookies 7,cookies 7] = false ∧
    choice many 2 [cookies 7,cookies 13] = false := by
  repeat' first | apply And.intro | rfl

theorem one_tick :
    result {} bake cut [act7 3,act8] = some (.claim (owes bake (cookies 7))) ∧
    result {} bake cut [act7 4,act8] = some (.claim (owes bake (cookies 8))) ∧
    result {} bake ⟨8,3⟩ [act7 4,act8] = some (.selectOne 10) ∧
    result {} bake ⟨8,4⟩ [act7 4,act8] = some (.selectOne 20) ∧
    result {} bake cut [act7 5,act8] = none ∧
    result {} bake cut [act7 3,{act8 with uid:=1}] = none ∧
    result {} bake cut [packet 3,act8] = some (.claim (owes bake (cookies 7))) ∧
    result {} bake cut [packet 4,act8] = some (.claim (owes bake (cookies 8))) ∧
    result {count:=.sent} bake cut [packet 4 .sent,act8] =
      some (.claim (owes bake (cookies 7))) ∧
    result {} bake cut [letter 1 9 20 (cookies 7) ⟨8,1⟩ (some ⟨8,2⟩),act8] =
      some (.claim (owes bake (cookies 8))) ∧
    result {} bake cut [letter 1 10 21 (cookies 7) ⟨8,1⟩ (some ⟨8,2⟩)] =
      some (.selectOne 20) ∧
    result {} bake cut [letter 1 10 20 (cookies 7) ⟨8,1⟩ none] = some (.selectOne 20) := by
  repeat' first | apply And.intro | rfl

theorem performed :
    result {} bake cut [hand 1 7 8 3,act8] = some .discharged ∧
    result {} bake cut [hand 1 7 8 4,act8] = some (.claim (owes bake (cookies 8))) ∧
    result {} bake cut [act7 2,oral 2 10 20 (cookies 8) 8 3] =
      some (.claim (owes bake (cookies 7))) ∧
    result {} bake cut [act7 2,hand 2 8 8 5] = some (.claim (owes bake (cookies 7))) ∧
    result {} bake cut [act7 2,hand 2 7 8 5] = some .discharged ∧
    result {} bake cut [act8,hand 3 8 8 6] = some .discharged ∧
    result {} (contract .creditor) cut [act8] = some (.selectOne 10) ∧
    result {} (contract (.outsider 30)) cut [act7 4] = some (.selectOne 10) ∧
    result {after:=.expression} (contract (.outsider 30)) cut [act7 4] =
      some (.claim (owes (contract (.outsider 30)) (cookies 7))) ∧
    result {} (contract (.outsider 30)) cut [hand 1 7 8 4] = some .discharged := by
  repeat' first | apply And.intro | rfl



inductive Path where | privateChoice | court | officer
  deriving Repr, DecidableEq
def argument (preserve courtSelects : Bool) :=
  if !preserve then Path.privateChoice else if courtSelects then .court else .officer

theorem rejected (p c : Bool) : argument p c = .privateChoice ↔ p = false := by
  cases p <;> cases c <;> decide

inductive Wording where | context | isolated
  deriving Repr, DecidableEq
def refrains (r : Wording) (a : Case) := if r == .context then a.d else a.k

def stop := {bake with acts:=[cookies 7,refrain]}
def desist := oral 20 20 10 refrain 8 7

theorem negative :
    result {} stop cut [desist] = some (.claim (owes stop refrain)) ∧
    (owes stop refrain).debtor = refrains .context stop ∧ refrains .isolated stop = 20 ∧
    award {} stop cut [desist] [owes stop refrain] = true ∧
    award {} stop cut [desist] [owes stop refrain,owes stop (cookies 7)] = false ∧
    result {} bake cut [oral 91 90 10 (cookies 7) 8 4,oral 92 91 10 (cookies 8) 8 6] =
      some (.selectOne 20) := by
  repeat' first | apply And.intro | rfl

end Dogma.Alternative
