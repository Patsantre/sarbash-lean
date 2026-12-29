import Dogma.LinkedReasons
import Dogma.SecondaryReviewFacts
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 19000000
namespace Dogma.RefundDoubt.Other.Linked.Examples
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Inbox.Bases.SecondLook.Trials (build pay packet msg debit demand askQ)


def quiet := packet []
def ask (t : Repeat.Test) (u := Pair.Unit.each) (el := ElectionRule.fullDocument) :=
  askQ (test := t) (unit := u) (el := el) (ids := [20,25])
def author := ask .unaware
def quoteQ := ask .literal
def bothFor (j n : Nat) : Position := ⟨j,n,none,0,n,true,true⟩
def justK (j n : Nat) : Position := ⟨j,n,none,0,n,true,false⟩
def justD (j n : Nat) : Position := ⟨j,n,none,0,n,false,true⟩
def usedD (j n k : Nat) : Position := ⟨j,n,some .repeatRegress,k,n-k,false,true⟩
def usedK (j n k : Nat) : Position := ⟨j,n,some .refund,k,n-k,true,false⟩
def freePair := [bothFor 20 39, bothFor 25 61]
def after17 := [usedD 20 39 17, bothFor 25 61]
def onlyK := [justK 20 39, justK 25 61]
def afterD := [pay 20 4 1 39,pay 25 4 1 61]
def firstCost := pay 20 4 1 39
def secondCost := pay 25 4 1 61
def fact (i : Request) (j : Nat) (b : Option Bool) : Request :=
  let old := i.base.facts
  let f := {old with grounds := fun n =>
    if j = n then some ⟨1,0,{refund:=b, surety:=some true}⟩ else old.grounds n}
  {i with base := {i.base with facts := f}}
def former (i : Request) (q := quoteQ) (s := quiet) (v := Bases.Reading.separate) :=
  Other.check v i s q
def joined (i : Request) (q := quoteQ) (s := quiet) :=
  if NoticeLog.admits i s q then former (NoticeLog.complete i s q) q s else none
def rest9 (i : Request) (j : Nat) (q := quoteQ) :=
  (frame .separate i quiet q).map fun f =>
    (capacity f.book.answer.principal j, Separate.cash i j .refund, Separate.remainder i f.book j)
def middle := packet [msg 13 24]
def incomplete := {quiet with delivered:=⟨.yes,.unknown⟩}
def early := packet [msg 12 13 .yes]
def rare := packet [msg 12 13 .unknown]


def split (g : Option Bool := none) (n := 9) (paid := false)
    (told : Option Bool := some false) (kn : Option Bool := some false)
    (mark := 11) (id := 15) (payer := 2) (fromK := 1) (toD := 2)
    (ds : List Integrated.Document := []) (row := 15)
    (extra : List Life.Event := []) (ms : List Model.Recourse := [])
    (back : List DerivedReturn.Payout := []) :=
  let a := [pay 10 2 1 100,pay 11 payer 1 9,{pay id fromK toD n with order:=row}]
  let later := if paid then [pay 40 2 4 17] else []
  let ids := if paid then [debit 40] else []
  fact (build (a ++ afterD ++ later ++ extra)
    ([debit id mark .refund] ++ ids ++ ms)
    ((if paid then [demand 39] else []) ++ ds) back (told:=told) (knows:=kn)) 11 g
def raw11 := split none (paid:=true) (told:=none)
def paid11 := split none (paid:=true)
def denied11 := split (some false) (paid:=true)
def text11 := split none (ds:=[demand 61 25])
def later11 (g : Option Bool) (n := 5) :=
  split g 4 (extra:=[pay 50 1 2 n]) (ms:=[debit 50 11 .refund])
def toP (path : Path) (n : Nat) (src := 20) :=
  split none (extra:=[pay 50 (if path=.refund then 1 else 2) 4 n]) (ms:=[debit 50 src path])
def twoPaths := split none (paid:=true) (extra:=[pay 50 1 4 7]) (ms:=[debit 50 25 .refund])
def wrongDay := packet [] 24

def twice11 (g : Option Bool) :=
  let i := build [pay 10 2 1 100,pay 11 2 1 9,pay 15 1 2 4,pay 16 1 2 5,
    firstCost,secondCost] [debit 15 11 .refund,debit 16 11 .refund]
  fact i 11 g

def positions (i : Request) (q := quoteQ) (s := quiet) (m := Mode.ordinary) :=
  fromList m .separate i s q
def known := split (some true) (paid:=true) (kn:=some true)
def proof (i : Request) (q := quoteQ) (s := quiet) :=
  (frame .separate i s q).map fun f => (returns i.input).map fun e =>
    (e.id,match authorize f.book.answer.principal i.input.evidence i.input.story.rules e with
      | .ok _ => some E.Status.supported
      | .error (.condition u) => some u
      | _ => none)

def why (i : Request) (s := quiet) (q := quoteQ) :=
  (inspect .ordinary .separate i s q).2.map fun u =>
    u.2.map fun a => (a.1.id,match a.2.2 with
      | .ok _ => some E.Status.supported
      | .error (.condition w) => some w
      | _ => none)
def code (i : Request) :=
  match (inspect .ordinary .separate i quiet quoteQ).1.first with
  | .error (.history (.primary (.recovery n (.condition w)))) => some (n,w)
  | _ => none

theorem replay :
    former raw11 = none ∧ joined raw11 = some after17 ∧
    positions raw11 = some after17 ∧ positions paid11 = some after17 ∧
    positions denied11 = some after17 ∧
    positions raw11 author middle = some [usedD 20 39 17,justK 25 61] ∧
    positions raw11 quoteQ middle = some after17 ∧
    positions paid11 quoteQ middle = none ∧ positions raw11 quoteQ incomplete = none ∧
    positions raw11 quoteQ wrongDay = none ∧
    positions raw11 (ask .literal .together) = some [usedD 20 39 17,justD 25 61] ∧
    positions twoPaths = some [usedD 20 39 17,usedK 25 61 7] ∧
    positions twoPaths (ask .literal .together) = none := by
  repeat' first | apply And.intro | rfl

theorem divided :
    former (twice11 none) = none ∧
    positions (twice11 none) = some freePair ∧
    positions (twice11 (some false)) = some freePair ∧
    positions (twice11 (some true)) author = some freePair ∧
    why (twice11 none) = some [(15,some .unknown),(16,some .unknown)] ∧
    why (twice11 (some false)) = some [(15,some .excluded),(16,some .excluded)] ∧
    code (twice11 none) = some (15,.unknown) ∧
    code (twice11 (some false)) = some (15,.excluded) ∧
    rest9 (twice11 none) 11 = some (9,9,0) ∧
    rest9 (later11 none 5) 11 = some (9,9,0) ∧
    positions (later11 none 5) = some freePair ∧ positions (later11 none 6) = none ∧
    why raw11 = some [(15,some .unknown),(40,some .supported)] ∧
    why denied11 = some [(15,some .excluded),(40,some .supported)] := by
  repeat' first | apply And.intro | rfl

theorem attacks :
    positions (split none 10) = none ∧ positions (split none 0) = none ∧
    positions (split none (mark:=10)) = none ∧ positions (split none (mark:=20)) = none ∧
    positions (split none (payer:=3)) = none ∧ positions (split none (toD:=4)) = none ∧
    positions (split none (fromK:=3)) = none ∧ positions (split none (row:=11)) = none ∧
    positions (split none 4 (extra:=[pay 50 1 2 5]) (ms:=[debit 15 11 .refund])) = none ∧
    positions (split none 4 (extra:=[pay 50 1 4 5]) (ms:=[debit 50 11 .refund])) = none ∧
    positions (split none 4 (extra:=[pay 50 1 2 5]) (ms:=[debit 50 20 .refund])) = none ∧
    positions (split none 4 (extra:=[pay 50 1 2 5]) (ms:=[debit 50 11 .refund,debit 50 20 .refund])) = none ∧
    positions (toP .refund 40) = none := by
  repeat' first | apply And.intro | rfl

end Dogma.RefundDoubt.Other.Linked.Examples
