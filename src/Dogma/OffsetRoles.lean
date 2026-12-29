import Dogma.OffsetVetoForms
import Dogma.SecondaryMeans
import Dogma.OffsetReversion
import Dogma.AssumptionDefence
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2500000
namespace Dogma.Offset.Veto.Roles
open Hearing.Examples Secondary Plural



inductive Version where | quoted | explanation
  deriving Repr, DecidableEq
structure Permission where
  fromPrincipal : Bool
  guarantee : Bool := false
  pact : Bool := false
  toTransfer : Bool := false
  deriving Repr, DecidableEq

def refused (v : Version) (p : Permission) :=
  p.fromPrincipal && !(match v with
    | .quoted => p.guarantee || p.pact
    | .explanation => p.toTransfer)
theorem refusal (v : Version) (p : Permission) :
    refused v p=true ↔ p.fromPrincipal=true ∧
    ((v=.quoted ∧ p.guarantee=false ∧ p.pact=false) ∨
     (v=.explanation ∧ p.toTransfer=false)) := by
  cases v <;> simp [refused,Bool.and_eq_true]

def invoke (v : Version) (p : Permission) (f : Hearing.File) :=
  {f with prohibited:=f.prohibited || refused v p}
def guarantee (v : Version) (p : Permission) (arrived := true) :=
  let f := record 8 8 8
  let d := if arrived then f else {f with d:=changeNotice f.d {f.d.notice.what with received:=none}}
  closePair (invoke v p d)

def relation (d : Pair) : Secondary.Relation :=
  ⟨d.active.b,3,d.active.b.units,atDay 1,.security true,true⟩
def blocked (n : Nat) (stop : Bool) :=
  let d := (record 8 n n).d
  let without := {d with passive:={d.passive with bars:=if stop then [.alimony] else []}}
  let ability := Secondary.Means.could (relation d) {} without (atDay 3)
  let limit := if ability then min 8 n else 0
  (limit==8,Secondary.Means.access .uncovered 8 limit,Secondary.Means.access .complete 8 limit,
   Secondary.Means.access .exhaust 8 limit)

theorem distinct :
    guarantee .quoted {fromPrincipal:=true}=some ⟨8,8,0,0⟩ ∧
    guarantee .quoted {fromPrincipal:=true,guarantee:=true}=some ⟨0,0,0,8⟩ ∧
    guarantee .quoted {fromPrincipal:=true,pact:=true} false=some ⟨8,8,0,0⟩ ∧
    guarantee .quoted {fromPrincipal:=true,pact:=true}=some ⟨0,0,0,8⟩ ∧
    guarantee .quoted {fromPrincipal:=true,toTransfer:=true}=some ⟨8,8,0,0⟩ ∧
    guarantee .explanation {fromPrincipal:=true,toTransfer:=true}=some ⟨0,0,0,8⟩ ∧
    blocked 8 false=(true,0,0,0) ∧ blocked 3 false=(false,5,8,0) ∧
    blocked 8 true=(false,8,8,8) := by
  repeat' first | apply And.intro | rfl

def shared : Passive.Debt :=
  let z := ShareBack.Trials.charge 5 0
  {z with file:={z.file with group:={z.file.group with payers:=⟨10,[11]⟩}}}
def against := Against.Trials.claim shared 3 (some Against.Trials.cut)
theorem single :
    Against.Trials.result against=some (2,0,3,0) ∧
    Against.Trials.result {against with via:=11}=some (5,3,0,0) ∧
    Passive.demand shared 2 [10,11] 2=true ∧ Passive.demand shared 2 [10] 3=false := by
  repeat' first | apply And.intro | rfl

def moved (both : Bool) :=
  let d := normal.d
  let a := if both then Cession.replace d.active.b .creditor 3 else d.active.b
  let b := Cession.replace d.passive.b .debtor 3
  {normal with d:={d with active:={d.active with b:=a},passive:={d.passive with b:=b},notice:={d.notice with what:={d.notice.what with fromParty:=3}}}}
theorem alone :
    closePair (moved false)=some ⟨8,12,0,0⟩ ∧ closePair (moved true)=some ⟨0,4,0,8⟩ := by
  exact ⟨rfl,rfl⟩
end Dogma.Offset.Veto.Roles
