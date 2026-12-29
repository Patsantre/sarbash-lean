import Dogma.SeparateReasonsTable
import Dogma.LinkedRefundTests
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 19000000
namespace Dogma.RefundDoubt.Other.Linked.LocalReasons.Trials
open Dogma.RefundDoubt.Other.Linked.Examples (quiet quoteQ author freePair after17 onlyK fact middle early incomplete rest9)
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Inbox.Bases.SecondLook.Trials (build pay packet msg debit demand askQ)




structure Variant where
  first : Option Bool := none
  second : Option Bool := some false
  knows : Option Bool := some false
  n : Nat := 5
  recv : Nat := 2
  src : Nat := 12
  id : Nat := 86
  dup : Bool := false
  order : Nat := 16
  paid : Nat := 0
  claim : Bool := false
  other : Bool := false

def sample (v : Variant) : Request :=
  let v2 := {pay v.id 1 v.recv v.n with order:=v.order}
  let d2 := debit v.id v.src .refund
  let i := build ([pay 10 2 1 100,pay 11 2 1 4,pay 12 2 1 5,pay 15 1 2 4,
    v2,pay 20 4 1 39,pay 25 4 1 61] ++
    (if v.paid=0 then [] else [pay 40 2 4 v.paid]) ++
    (if v.other then [pay 47 1 4 1] else []))
    ([debit 15 11 .refund,d2] ++ (if v.dup then [d2] else []) ++
     (if v.paid=0 then [] else [debit 40]) ++
     (if v.other then [debit 47 20 .refund] else []))
    (if v.claim then [demand 39] else []) (told:=none) (knows:=v.knows)
  fact (fact i 11 v.first) 12 v.second

def twin : Variant := {}
def mixed : Variant := {knows:=some true, paid:=17, claim:=true}
def run (v : Variant) (mode : Mode := .ordinary) (q := quoteQ) (s := quiet) :=
  fromList mode .separate (sample v) s q
def prior (v : Variant) (mode : Mode := .ordinary) (q := quoteQ) (s := quiet) :=
  Linked.fromList mode .separate (sample v) s q
def cmp (v : Variant) (q := quoteQ) (s := quiet) := run v .compareLiteral q s
def why (v : Variant) :=
  (inspect .compareLiteral .separate (sample v) quiet quoteQ).2.map fun pair =>
    pair.2.map fun a => (a.1.id, match a.2.2 with
      | .ok _ => some E.Status.supported
      | .error (.condition u) => some u
      | _ => none)

def oneSource (g : Option Bool) :=
  let i := build [pay 10 2 1 100,pay 11 2 1 9,pay 15 1 2 4,
    {pay 86 1 2 5 with order:=16},pay 20 4 1 39,pay 25 4 1 61,pay 40 2 4 17]
    [debit 15 11 .refund,debit 86 11 .refund,debit 40] [demand 39]
    (told:=none) (knows:=some true)
  fact i 11 g
def closed (id : Nat) (w : E.Status) : Except Integrated.Error Integrated.Report :=
  .error (.history (.primary (.recovery id (.condition w))))

theorem beforeAnyElection :
    prior twin = none ∧ prior {twin with second:=none} = none ∧
    run twin = some freePair ∧ run {twin with second:=none} = some freePair ∧
    run {twin with first:=some false,second:=none} = some freePair ∧
    run twin .ordinary author = some freePair ∧
    rest9 (sample twin) 11 = some (4,4,0) ∧ rest9 (sample twin) 12 = some (5,5,0) := by
  repeat' first | apply And.intro | rfl

theorem firstObstacle :
    Linked.fromList .compareLiteral .separate (oneSource none) quiet quoteQ = none ∧
    fromList .compareLiteral .separate (oneSource none) quiet quoteQ = some after17 ∧
    fromList .compareLiteral .separate (oneSource (some false)) quiet quoteQ = some after17 ∧
    prior mixed .compareLiteral = none ∧ run mixed = none ∧
    cmp mixed = some after17 ∧ cmp mixed author = none ∧
    cmp mixed quoteQ middle = some after17 ∧ cmp mixed quoteQ early = none ∧
    cmp mixed quoteQ incomplete = none := by
  repeat' first | apply And.intro | rfl

theorem refused :
    (report .compareLiteral .separate (sample mixed) quiet quoteQ).first = closed 15 .unknown ∧
    (report .compareLiteral .separate (sample mixed) quiet quoteQ).reviewed =
       some (closed 15 .unknown) ∧
    why mixed = some [(15,some .unknown),(86,some .excluded),(40,some .excluded)] ∧
    why {mixed with first:=some false,second:=none} =
      some [(15,some .excluded),(86,some .unknown),(40,some .excluded)] := by
  repeat' first | apply And.intro | rfl

theorem counterexamples :
    run {twin with n:=6}=none ∧ run {twin with recv:=4}=none ∧
    run {twin with src:=11}=none ∧ run {twin with src:=20,order:=24}=none ∧
    run {twin with id:=15}=none ∧ run {twin with dup:=true}=none ∧
    run {twin with order:=11}=none ∧ cmp {mixed with paid:=40}=none ∧
    cmp {mixed with other:=true}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.RefundDoubt.Other.Linked.LocalReasons.Trials
