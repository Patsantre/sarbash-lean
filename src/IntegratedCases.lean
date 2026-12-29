import IntegratedSafety
import Comparison
import FixReturnInputs
import FixFilingCases
set_option autoImplicit false
namespace Revision.Integrated.Tests
open Life Life.Ledger Mixed Comparison

def proposals (t : Case) : List ProposalCheck.Offer :=
  t.pick.toList.map fun q => ⟨t.source,t.path.pool,q⟩

theorem enumerated (t : Case) : ProposalCheck.Encodes t.input (proposals t) := by
  intro j k
  cases h : t.pick <;> by_cases a : t.source = j <;> by_cases b : t.path.pool = k <;>
    simp [proposals,Case.input,ProposalCheck.paths,h,Option.toList,a,b,Ne.symm,
      eq_comm (a := j),eq_comm (a := k)]

def request (t : Case) : Request :=
  {migrate t.input _ (enumerated t) with
    documents := t.filing.toList.map (Document.mk 110)}

theorem same_input (t : Case) : (request t).input = t.input :=
  (ProposalCheck.restored (enumerated t)).1



def recorded (i : Input) (offers : List ProposalCheck.Offer := [])
    (documents : List Document := []) (payouts : List DerivedReturn.Payout := []) : Request :=
  ⟨⟨i.story,i.evidence.facts,i.evidence.awareness,i.offsets,offers⟩,documents,payouts⟩

def back := DerivedReturn.Tests.back
def closed := {request (pair "G02" 1 1) with payouts := [back]}
def paidLater := request (pair "G02-filing" 1 1 (some (file 1)) (pos := 6))
def afterFiling := {paidLater with payouts := [{back with order := 7}]}
def again := {back with id := 7,order := 7}
def part := request (pair "G14" 2 1 (some (file 2)) (pos := 6))

def shift (i : Input) (id pos : Nat) : Input :=
  let b := i.story
  {i with story := {b with raw := {b.raw with events := b.raw.events.map fun e =>
    if e.id = id then {e with order := pos} else e}}}

def incoming (sender recipient : Person) : Request :=
  recorded (shift DerivedReturn.Tests.incoming 8 10) [⟨7,.excess,.repeatRegress⟩]
    [⟨121,⟨7,4,8,sender,recipient,1⟩⟩] [{DerivedReturn.Tests.toIncoming with order := 11}]



def full (reuse := false) :=
  recorded (shift (DerivedReturn.Tests.combination reuse) 9 10)
    [⟨5,.credited,.suretyRight⟩,⟨7,.excess,.repeatRegress⟩] [⟨131,⟨7,4,9,4,2,2⟩⟩]
    [{DerivedReturn.Tests.finish with order := 11}]

def incomplete : Request :=
  let a := full
  {a with base := {a.base with
    offers := [⟨7,.excess,.repeatRegress⟩]
    facts := {a.base.facts with grounds := fun _ => some ⟨1,0,{refund := some true}⟩}}}

def allFaults : Request :=
  let a := incomplete
  {a with base := {a.base with offers := [⟨7,.excess,.suretyRight⟩]}
          documents := [⟨132,⟨7,4,12,4,2,1⟩⟩]}



def vova (debtorPaid := 2) (own := true) (derived := true)
    (repeatOwn := false) (repeatDerived := false) : Request :=
  let t := pair "V" 1 1
  let b := t.story
  let es := b.raw.events.map fun e =>
    if e.id = 3 then {e with fact := .paid 2 1 2 debtorPaid} else e
  let direct := (if own then [6] else []) ++ (if repeatOwn then [8] else [])
  let st := {b with
    raw := {b.raw with events := es ++ direct.map fun k => VChecks.e k 4 (.paid 1 2 2 1)}
    rules := {b.rules with reimbursements :=
      b.rules.reimbursements ++ direct.map fun k => ⟨k,3,.refund⟩}}
  let returns := (if derived then [again] else []) ++
    (if repeatDerived then [{back with id := 8,order := 8}] else [])
  { base := {story := st, facts := (early {refund := some true}).facts
             awareness := t.evidence.awareness,offers := [⟨4,.excess,.repeatRegress⟩]}
    payouts := returns }



def net (p : Person) : List Event → Int
  | [] => 0
  | e :: es =>
    match e.fact with
    | .paid x y _ n => net p es + (if y = p then (n : Int) else 0) -
      (if x = p then (n : Int) else 0)
    | _ => net p es

def balanceV (z : Report) :=
  let b := (z.query 4).balance
  (z.history.map Event.id,z.answer.principal.book.remaining,
    (z.answer.accounts 3).paid,b.returned,b.dueToSurety,b.dueToDebtor,
    net 1 z.history,net 4 z.history,net 2 z.history)

def gates (s : Request) (p : Policy := strict) :=
  match evaluate s p with
  | .ok z => Except.ok (true,z.hasPlan,z.offersOK,z.filingsOK)
  | .error (.checks _ z) => .ok (false,z.hasPlan,z.offersOK,z.filingsOK)
  | .error (.history e) => .error e

def run (s : Request) (p : Policy := strict) :=
  match evaluate s p with
  | .ok z => Except.ok z.answer.principal.book.remaining
  | .error e => .error e

def stmt (s : Request) :=
  (evaluate s).map fun z => z.documents.map fun d =>
    (d.key,d.row.spent,d.row.available,d.row.problem .checkBalance)

def effects (s : Request) (j := 4) :=
  (evaluate s).map fun z =>
    let a := (z.query j).regress
    (a.regress.chosen,a.filed,a.received,a.effect .checkBalance .filing1239,
      a.effect .checkBalance .receipt1238,(z.query j).balance.dueToDebtor)

def status (s : Request) (p : Policy := strict) :=
  match evaluate s p with
  | .ok _ => "ok"
  | .error (.history e) => formatLine e
  | .error (.checks _ _) => "checks"

end Revision.Integrated.Tests
