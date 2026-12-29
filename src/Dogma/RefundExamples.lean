import Dogma.Refund
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Cession.Return.Trials
open Warranty.Trials Cession.Trials

def extra := finding (.furtherPact 4)
def loan : Cost := ⟨11,7,.furtherPact 4,10,10,5,0,0,m⟩
def suit (v : Test) (a : Allocation) (xs : List Warranty.Finding)
    (lost := 100) (paid := 80) (cs := [loan]) :=
  let price := match xs with | [] => extra.why | f::_ => f.why
  Return.claim m ⟨m,price,[],true,true⟩ v a paid 100 lost 21 25 xs cs

theorem violation :
    suit .list .entire [extra] = .due 80 5 ∧
    suit .together .entire [extra] = .outside ∧
    suit .together .entire [broken,extra] = .due 80 5 ∧
    suit .list .entire [broken,extra] = .due 80 5 ∧
    suit .list .entire [] = .outside ∧
    suit .list .entire [extra] 100 0 = .due 0 5 ∧
    suit .list .entire [extra] 100 80 [{loan with anyway:=5}] = .due 80 0 ∧
    suit .list .entire [finding (.furtherPact 4) 12 12] = .assess := by
  repeat' first | apply And.intro | rfl

theorem ratio :
    suit .list .entire [extra] 40 80 [] = .due 80 0 ∧
    suit .list .equalUnit [extra] 40 80 [] = .due 32 0 ∧
    suit .list (.value 20) [extra] 40 80 [] = .due 20 0 ∧
    suit .list .unpriced [extra] 40 80 [] = .assess ∧
    suit .list .equalUnit [extra] 40 81 [] = .assess ∧
    suit .list .equalUnit [extra] 100 80 [] = .due 80 0 ∧
    suit .list (.value 20) [broken] 100 80 [] = .due 80 0 ∧
    suit .list .unpriced [broken] 100 80 [] = .due 80 0 ∧
    suit .list (.value 20) [broken] 0 80 [] = .due 0 0 ∧
    suit .list .equalUnit [extra] 0 80 [] = .due 0 0 := by
  repeat' first | apply And.intro | rfl

def costs (expense usual shared : Nat) (id := 11) (right := 7) : Cost :=
  ⟨id,right,.foundational 87,15,23,expense,usual,shared,m⟩
def response (shown expense usual included own : Nat) :=
  match Return.claim m ⟨m,broken.why,[],true,true⟩ .list .entire 7000 10000 10000 21 shown [broken]
    [costs expense usual included 11 (if own=1 then 7 else 8)] with
  | .due base additional => [base,additional,base+additional]
  | .assess => [0,13]
  | .outside => []

theorem costsOnly :
    response 22 120 50 20 1 = [7000,0,7000] ∧ response 23 120 50 20 1 = [7000,50,7050] ∧
    response 23 120 50 20 0 = [7000,0,7000] ∧ response 23 40 50 20 1 = [0,13] ∧
    suit .list .entire [broken] 100 80 [costs 120 50 20,costs 120 50 60 12] = .due 80 60 ∧
    suit .list .entire [broken] 100 80 [costs 120 50 20,costs 120 50 61 12] = .assess ∧
    suit .list .entire [broken] 100 80 [costs 120 50 20,costs 120 50 20] = .assess := by
  repeat' first | apply And.intro | rfl

def acceptance (accepted : List Key) (allowed := true) (known := true) : Risk :=
  ⟨m,.objection 13,accepted,allowed,known⟩

def short (p : Risk) (also : List Warranty.Finding := []) :=
  Return.claim m p .list .equalUnit 80 100 40 21 25 (finding (.objection 13)::also) []

theorem agreed :
    short (acceptance [])=.due 32 0 ∧ short (acceptance [13])=.outside ∧
    short (acceptance [14])=.due 32 0 ∧ short (acceptance [13] false)=.due 32 0 ∧
    short (acceptance [] true false)=.assess ∧
    short (acceptance [13]) [broken]=.assess ∧
    short {acceptance [13] with priceLoss:=broken.why} [broken]=.due 32 0 ∧
    short {acceptance [] with assignment:={m with next:=9}}=.assess := by
  repeat' first | apply And.intro | rfl

def buyer (toParty : Person) (facts : List Warranty.Finding) (cs : List Cost) :=
  let target := {m with next:=toParty}
  Return.claim target ⟨target,broken.why,[],true,true⟩ .list .entire 80 100 100 21 25 facts cs
def fee := costs 120 50 20
def theirs := {fee with assignment:={m with next:=9}}
def otherFinding := {broken with assignment:={m with next:=9}}

theorem differentBuyers :
    buyer 6 [broken] [fee]=.due 80 50 ∧
    buyer 9 [broken] [fee]=.outside ∧
    buyer 9 [otherFinding] [fee]=.due 80 0 ∧
    buyer 6 [broken] [fee,theirs]=.assess ∧
    buyer 9 [otherFinding] [fee,theirs]=.assess ∧
    buyer 9 [otherFinding] [fee,{theirs with id:=12}]=.due 80 50 ∧
    buyer 6 [broken] [fee,{theirs with id:=12}]=.due 80 50 := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Return.Trials
