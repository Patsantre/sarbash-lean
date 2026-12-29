import Dogma.ChattelPersonEntry
import Dogma.ChattelFirstTests
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 11500000
namespace Dogma.Redress.Chattel.PersonOrder.Probe
open Trials (f req)
open Price.Queue (Suit)
open Price.Queue.Tests (older left)
open Price.Queue.First.Tests (mid)
def newest (i : Nat) : Suit :=
  let z := Price.Queue.First.Tests.newest i
  {z with sale:={z.sale with price:={z.sale.price with source:=z.sale.x.debt.source}}}
def middle (p : Nat) : Suit :=
  let c := mid.sale.x
  let b := {c with debt:={c.debt with creditor:=p}}
  ⟨{mid.sale with x:=b,price:={mid.sale.price with debtor:=p,source:=b.debt.source}},req b⟩
def stock (p : Nat) := [older,middle p,newest 0]
def book (p : Nat) :=
  [left 100,Exchange.sent (middle p).sale.price 100 33 ⟨8,3⟩,
   Exchange.sent (newest 0).sale.price 100 34 ⟨8,4⟩]
def claims (p : Nat) := Price.Queue.field .rights .filing f (stock p) (book p)

def extra (i : Nat) : Suit :=
  let z := newest i
  let c := {z.sale.x with debt:={z.sale.x.debt with deal:=9,key:=19,source:=19},terms:=19}
  ⟨{z.sale with x:=c,price:={z.sale.price with deal:=9,key:=49,source:=19}},req c⟩
def four (i : Nat) := stock 7 ++ [extra i]
def paid := book 7 ++ [Exchange.sent (extra 0).sale.price 100 35 ⟨8,5⟩]
def rows (i : Nat) := Price.Queue.field .rights .filing f (four i) paid
def code (i : Nat) := (filedFirst (rows i)).map (fun x => x.debt.creditor)

def buyers (d : Nat) (v := Price.Queue.First.Reach.everyone) (k := ProofState.impossible) :=
  PersonOrder.sales v .rights .filing k f (four d) paid
def rent (c : Claim) := {c with title:=Replacement.Title.rent}
def leases (n : Nat) := (rows n).map rent
def tenant (n : Nat) (k := ProofState.impossible) :=
  general .everyone .breached .mature k f (leases n)
def issue (n : Nat) (x : Claim) :=
  direct .everyone .breached .mature .impossible f (leases n) x (req x)
theorem sameOwner :
    (candidates (rows 0)).map (fun x => x.debt.creditor)=[6,7] ∧
    code 0=[8,8] ∧ buyers 0=some (8,.suit) ∧ buyers 1=some (8,.suit) ∧
    buyers 0 .possible=some (7,.suit) ∧ buyers 0 .everyone .pending=none ∧
    exactClaim .everyone .impossible (rows 0)=none ∧
    exactClaim .everyone .impossible (rows 1)=some ((newest 0).sale.x,.suit) ∧
    tenant 0=some (8,.suit) ∧ tenant 0 .pending=none ∧
    issue 0 (rent (newest 0).sale.x)=none ∧
    issue 1 (rent (newest 0).sale.x)=some .suit := by
  repeat' first | apply And.intro | rfl

def different := (rows 0).map fun y =>
  if y.debt.key=19 then {y with debt:={y.debt with creditor:=9}} else y
theorem differentOwner :
    only (filedFirst different) 8=false ∧ first .everyone .impossible different=none ∧
    first .possible .impossible different=some (7,.suit) ∧
    first .everyone .pending (claims 6)=some (6,.creation) ∧
    first .everyone .impossible (claims 6)=some (6,.creation) ∧
    Price.Queue.First.pick .everyone .impossible (claims 6)=some ((newest 0).sale.x,.suit) ∧
    exactClaim .everyone .impossible (claims 6)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Chattel.PersonOrder.Probe
