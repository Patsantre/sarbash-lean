import Dogma.CrossBook
import Dogma.OrdinaryOnly



set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000
namespace Dogma.Offset
open Actor Foreign

def grant (mandate : Bool) : Tender :=
  {frame:={forDebtor (.money 1) 30 8 100 with directions:=
    if mandate then [instruction true false] else []},
   due:=⟨8,1⟩}

def request (n declared : Nat) (served : Option Moment) (m : Bool := true) : Pair :=
  let t := grant m
  let active : Bond := ⟨9,19,4,.agreement,20,30,.doAct,.money 1,n⟩
  ⟨⟨t.frame.principal,.on t.due,false,none,[],false⟩,
   ⟨active,.on ⟨10,0⟩,false,none,[],false⟩,
   ⟨17,17,⟨8,1⟩,⟨30,20,9,7,declared,served⟩⟩,some t⟩

def sheet (d : Pair) : Assets := ⟨d.passive,d.active⟩
def single (v : Reading) (d : Pair) (cut : Moment) :=
  run v (sheet d) cut [.offset d]

def openClaims (d : Pair) (v : Reading) :=
  single v d ⟨20,9⟩

def good := request 60 60 (some ⟨10,1⟩)
def large := request 120 120 (some ⟨10,1⟩)
def ordinary := {good with
  active:={good.active with b:={good.active.b with creditor:=10}}
  notice:={good.notice with what:={good.notice.what with fromParty:=10}}
  delegated:=none}

theorem one_iff (v : Reading) (d : Pair) (cut : Moment) (z : Bal) :
    single v d cut = some z ↔ Eligible v d cut ∧
      Consumed (sheet d).start z d.notice.what.amount := by
  simp only [single,run,Trace.ordered,List.map,List.all,Bool.and_true,if_true,execute]
  change (post v (sheet d) cut (sheet d).start (.offset d)).bind (fun y => some y) = _ ↔ _
  have h (k : Option Bal) : k.bind (fun y => some y) = k := by cases k <;> rfl
  rw [h,post_iff]
  simp [Permitted,sheet]

theorem independent :
    reciprocal good.active.b good.passive.b = false ∧
    reciprocal ordinary.active.b ordinary.passive.b = true ∧
    openClaims ordinary {} = some ⟨40,0,0,60⟩ ∧
    openClaims good {} = some ⟨40,0,0,60⟩ ∧
    openClaims large {} = some ⟨0,20,0,100⟩ ∧
    openClaims {good with delegated:=none} {} = none ∧
    openClaims (request 60 60 (some ⟨10,1⟩) false) {} = none := by decide

def changeActive (d : Pair) (b : Bond) := {d with active:={d.active with b:=b}}
def changeNotice (d : Pair) (x : Statement) := {d with notice:={d.notice with what:=x}}

theorem corresponding :
    openClaims (changeActive good {good.active.b with creditor:=31}) {} = none ∧
    openClaims (changeActive good {good.active.b with debtor:=21}) {} = none ∧
    openClaims (changeActive good {good.active.b with object:=.money 2}) {} = none ∧
    openClaims (changeNotice good {good.notice.what with fromParty:=10}) {} = none ∧
    openClaims (changeNotice good {good.notice.what with passive:=8}) {} = none ∧
    openClaims (changeNotice good {good.notice.what with active:=8}) {} = none ∧
    openClaims (changeNotice good {good.notice.what with toParty:=21}) {} = none ∧
    openClaims {good with delegated:=some {grant true with selectPerson:=[.law]}} {} = none ∧
    openClaims {good with delegated:=some {grant true with due:=⟨7,0⟩}} {} = none := by decide

def bar (s : Stop) := {good with passive:={good.passive with bars:=[s]}}
def expired (d : Pair) := {d with passive:={d.passive with expiry:=some ⟨9,9⟩}}

theorem stops (s : Stop) : openClaims (bar s) {} = none := by cases s <;> decide

theorem prescription :
    openClaims (expired good) {expiry:=.author} = none ∧
    openClaims (expired ordinary) {expiry:=.author} = some ⟨40,0,0,60⟩ ∧
    openClaims (expired ordinary) {} = none ∧
    openClaims {good with active:={good.active with expiry:=some ⟨9,9⟩}} {expiry:=.author} = none ∧
    openClaims {good with active:={good.active with expiry:=some ⟨10,1⟩}} {} =
      some ⟨40,0,0,60⟩ ∧
    openClaims {good with active:={good.active with bars:=[.lifeHealth]}} {} = none := by decide

def early := request 60 60 (some ⟨8,1⟩)

theorem actual_time :
    single {} good ⟨10,0⟩ = none ∧ single {} good ⟨10,1⟩ = some ⟨40,0,0,60⟩ ∧
    openClaims (request 60 60 none) {} = none ∧
    openClaims (request 60 60 (some ⟨8,0⟩)) {} = none ∧
    openClaims early {} = none ∧
    single {early:=.carryForward} early ⟨9,9⟩ = none ∧
    single {early:=.carryForward} early ⟨10,0⟩ = some ⟨40,0,0,60⟩ ∧
    openClaims {early with active:={early.active with term:=.missing}} {} = some ⟨40,0,0,60⟩ ∧
    openClaims {early with active:={early.active with term:=.demand}} {} = some ⟨40,0,0,60⟩ ∧
    openClaims {early with active:={early.active with permittedEarly:=true}} {} =
      some ⟨40,0,0,60⟩ := by decide

def second (id : Nat) :=
  let d := request 60 60 (some ⟨10,2⟩)
  {d with notice:={d.notice with uid:=id}}
def afterCash :=
  let d := request 60 60 (some ⟨10,4⟩)
  {d with notice:={d.notice with uid:=20}}
def forty : Item Delivery := ⟨19,17,⟨10,3⟩,⟨7,10,20,.money 1,40⟩⟩
def withPayments (steps : List Step) := run {} (sheet good) ⟨10,9⟩ steps

theorem no_reuse :
    withPayments [.offset good,.cash forty] = some ⟨0,0,40,60⟩ ∧
    withPayments [.offset good,.offset (second 18)] = none ∧
    withPayments [.offset good,.cash forty,.offset afterCash] = none ∧
    withPayments [.cash forty,.offset afterCash] = some ⟨0,0,40,60⟩ ∧
    withPayments [.offset (request 60 25 (some ⟨10,1⟩)),.offset (request 60 25 (some ⟨10,2⟩))] = none ∧
    withPayments [.offset good,.cash {forty with what:={forty.what with recipient:=21}}] = none ∧
    withPayments [.offset (request 60 25 (some ⟨10,1⟩)),.offset (second 17)] = none ∧
    withPayments [.offset (request 60 25 (some ⟨10,1⟩)),.offset (second 18)] =
      some ⟨40,0,0,60⟩ ∧
    withPayments [.offset (request 60 25 (some ⟨10,1⟩)),.offset large] = none := by decide



open ForeignOffset.Probe in
theorem boundary :
    good.passive.b.debtor = terms.original ∧ good.passive.b.creditor = terms.creditor ∧
    good.passive.b.key = terms.debt ∧ good.passive.b.units = terms.principal ∧
    good.active.b.creditor = 30 ∧ good.active.b.units = 60 ∧
    good.notice.what.received = some ⟨10,1⟩ ∧
    check 10 30 30 false = .error (.history (.primary (.offset (.rejected 2 .signer)))) ∧
    single {} good ⟨10,2⟩ = some ⟨40,0,0,60⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset
