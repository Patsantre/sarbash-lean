import EqDBase
set_option autoImplicit false
namespace Compare.D

open Life Life.Model Life.Ledger
open Obligations.DebtAssumption
open Obligations.Surety (Moment)

abbrev Dossier := File Nat Nat Nat
abbrev Row := Obligations.ClaimTransfer.Entry Nat (Posting Nat Nat Nat)
abbrev Duty := Option (Obligations.Obligation Nat Nat)
def duty (payer holder amount : Nat) : Duty :=
  Obligations.Money.paymentDuty payer holder id amount


def reference (t : Terms) (agreement : EventId) : Ref Nat Nat :=
  ⟨81,t.debt,agreement,1,t.creditor,t.original,t.incoming⟩

def source (t : Terms) (start finish : Moment) : Source Nat Nat Nat :=
  { contract := 81
    claim := ⟨t.debt,t.original,t.creditor,1,t.principal,true,.ordinary⟩
    exercise := {maturity := .fixed ⟨1,1,by decide⟩}
    time := start, through := finish }


def external (cap : Capacity Nat Nat) (e : Event) : Option Row :=
  match e.fact with
  | .paid p k _ x => some ⟨e.debt,e.id,stamp e,.external ⟨p,k,1,x,cap⟩⟩
  | _ => none

def internalRow (e : Event) : Option Row :=
  match e.fact with
  | .paid p n _ x => some ⟨e.debt,e.id,stamp e,.internalPayment .subrogation p n 1 x⟩
  | _ => none

theorem externalFields (e : Event) (cap : Capacity Nat Nat) {p k d x : Nat}
    (shape : e.fact = .paid p k d x) :
    external cap e = some ⟨e.debt,e.id,⟨e.day,e.order⟩,.external ⟨p,k,1,x,cap⟩⟩ := by
  simp [external,shape,stamp]

theorem internalFields (e : Event) {p n x : Nat} (shape : e.fact = .paid p n p x) :
    internalRow e = some ⟨e.debt,e.id,⟨e.day,e.order⟩,.internalPayment .subrogation p n 1 x⟩ := by
  simp [internalRow,shape,stamp]

def terms (face : Nat) := {VChecks.t with principal := face}
def opening := VChecks.op
def pact := VChecks.e 2 2 (.agreed .creditorAndIncoming false false)
def outlay (x : Nat) := VChecks.e 3 3 (.paid 3 1 2 x)
def repay (r : Nat) := VChecks.e 4 3 (.paid 2 3 2 r)
def cut : Moment := ⟨3,4⟩



def caseN (face x : Nat) : Input :=
  VChecks.inp [opening,pact,outlay x] 3 VChecks.p (terms face)
def paidN (face x r : Nat) (path : Path) : Input :=
  VChecks.inp [opening,pact,outlay x,repay r] 3
    {VChecks.p with reimbursements := [⟨4,3,path⟩]} (terms face)

def makeFile (t : Terms) (start finish : Moment) (agreement : Nat)
    (entries : List Row) (sign : Option Moment := none)
    (cl : Clause := .ordinary) : Dossier :=
  let a : Agreement Nat Nat :=
    ⟨reference t agreement,.creditorAndIncoming,⟨t.business,t.business,t.business⟩,cl,none⟩
  { debt := source t start finish
    agreement := a
    facts := {completeThrough := finish, assents := (sign.map a.simultaneous).getD []}
    journal := entries }



def fileN (face x : Nat) (refunds : List Event := []) (cap : Capacity Nat Nat := .principal) :=
  makeFile (terms face) (stamp opening) cut pact.id
    ((external cap (outlay x)).toList ++ refunds.filterMap internalRow) (some (stamp pact))

theorem sharedInput (n x r : Nat) :
    let h := paidN n x r (.incomingRight x false)
    let f := fileN n x [repay r]
    h.raw.terms = ⟨7,1,2,3,4,n,true⟩ ∧ h.through = some cut.day ∧
    h.raw.asOf = cut.day ∧ h.rules.funds = .ownExpense ∧
    h.raw.events = [opening,pact,outlay x,repay r] ∧
    h.rules.reimbursements = [⟨4,3,.incomingRight x false⟩] ∧
    f.debt.claim.id = h.raw.terms.debt ∧ f.debt.claim.quantity = n ∧
    f.debt.time = stamp opening ∧ f.debt.through = cut ∧ f.facts.completeThrough = cut ∧
    f.agreement.ref = reference h.raw.terms pact.id ∧
    f.facts.assents = f.agreement.simultaneous (stamp pact) ∧
    f.journal = [⟨7,3,stamp (outlay x),.external ⟨3,1,1,x,.principal⟩⟩,
       ⟨7,4,stamp (repay r),.internalPayment .subrogation 2 3 1 r⟩] ∧
    prior h.raw (repay r) = (caseN n x).raw ∧
    (stamp (outlay x)).before (stamp (repay r)) = true := by
  repeat' first | apply And.intro | rfl

end Compare.D
