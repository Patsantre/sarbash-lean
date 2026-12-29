import Dogma.PublicJointOffset
set_option autoImplicit false
namespace Dogma.Plural.Against.Forms
open Passive
def deal := ShareBack.Trials.charge 100 20
def counter (n : Nat) (delivered : Bool) :=
  Trials.claim deal n (if delivered then some Trials.cut else none)

def limit (z : Book) (p : Person) :=
  if ready deal && deal.file.group.payers.member p then z.due else 0

def balances (n : Nat) (given : Bool) :=
  (ledger .receipt (counter n given) Trials.cut []).map fun a =>
    [limit a.book 10,limit a.book 11,limit a.book 12,a.used,a.counter]

def settleBy (n : Nat) (net : Bool) :=
  if net then ledger .receipt (counter n true) Trials.cut []
  else (report deal Trials.cut [ShareBack.Pair.wire 1 10 20 n]).map fun z =>
    Accounts.mk z 0 (sum z.credits) 0

inductive Target where
  | outside
  | monetary (xs : Table)
  | replacement (fromParty : Person) (item : Object)
  deriving Repr, DecidableEq



def target (z : Book) (replacement : Bool) : Option Target :=
  if !ShareBack.single deal z 10 then some .outside
  else if replacement then some (.replacement 11 (.thing 41))
  else (ShareBack.bill deal.file 10 none).map Target.monetary

def describe (n : Nat) (net pact : Bool) : Option (List Nat) := do
  let a ← settleBy n net
  match ← target a.book pact with
  | .outside => return [0,0,0,a.book.due,a.cash]
  | .replacement _ _ => return [2,0,0,a.book.due,a.cash]
  | .monetary xs =>
    let one ← find xs 11
    let two ← find xs 12
    return [1,one,two,a.book.due,a.cash]

theorem archives :
    balances 125 true = some [0,0,0,120,5] ∧ balances 119 true = some [1,1,1,119,0] ∧
    balances 119 false = some [120,120,120,0,119] ∧
    describe 119 true false = some [0,0,0,1,0] ∧ describe 119 false false = some [0,0,0,1,119] ∧
    describe 120 false false = some [1,40,40,0,120] ∧ describe 120 true false = some [1,40,40,0,0] ∧
    describe 130 true true = some [2,0,0,0,0] ∧ describe 130 false true = some [2,0,0,0,120] ∧
    (settleBy 130 false).map (fun a => a.book.excess) = some 10 ∧
    (settleBy 130 true).map Accounts.counter = some 10 := by decide

end Dogma.Plural.Against.Forms
