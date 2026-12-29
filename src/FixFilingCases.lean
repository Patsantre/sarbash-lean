import FixFilingLink



set_option autoImplicit false
namespace Revision.FilingReview.Tests
open Life Life.Ledger Mixed

def dossier (pick : Option Path) : Evidence :=
  {facts := ⟨fun _ => some ⟨4,4,{refund := some true}⟩,fun _ _ => some ⟨4,4,⟨some 4,some true⟩⟩⟩
   awareness := fun _ => some ⟨4,4,⟨some false,some false⟩⟩
   select := fun i p => if i == 4 && p == .excess then pick else none}

def pair (n : Nat) (pick : Option Path := some .repeatRegress) : Input :=
  ⟨Compare.D.pairZ n n n n, dossier pick, {}⟩

def add (i : Input) (es : List Event) (rs : List Model.Recourse) : Input :=
  let z := i.story
  {i with story := {z with raw := {z.raw with events := z.raw.events ++ es}
                           rules := {z.rules with reimbursements := z.rules.reimbursements ++ rs}}}

def onDay (i : Input) (day : Day) : Input :=
  {i with story := {i.story with raw := {i.story.raw with asOf := day},through := some day}}

def receive (i : Input) (n : Nat) (pos := 5) (day := 4) (id := 5) (reg := true) : Input :=
  add i [⟨id,7,day,pos,.paid (if reg then 2 else 1) 4 2 n⟩]
    [⟨id,4,if reg then .repeatRegress else .refund⟩]

def posted (n r : Nat) : Input := receive (pair n) r

def file (n : Nat) (pos := 5) (day := 4) : Filing := ⟨4,day,pos,4,2,n⟩

def event (id : Nat) (f : Fact) : Event := ⟨id,51,id,1,f⟩
def cash (id payer dest amount : Nat) := event id (.paid payer dest 2 amount)
def act (n : Nat) : B.Statement :=
  ⟨73,2,1,some ⟨n,2⟩,⟨n,2⟩,some true,some true,some true,some true,some true⟩
def letters : Notice.File :=
  { titles := fun j => if j = 73 then some ⟨2,2,⟨2,0⟩⟩ else none
    statements := fun j => if j = 83 then some (act 3) else if j = 84 then some (act 4) else none
    ref := fun j => if j = 3 ∨ j = 4 then some (80+j) else none }
def rules : Model.Rules :=
  {release := .establishedUnlessDeclined, afterRefusal := .residual,
   wording := .contextual, priority := .unresolved, contractualConsent := true,
   reading := Surety.contextual, funds := .ownExpense, offsetBy := .counterparty}
def evidence (s : Option Path) : Evidence :=
  {facts := ⟨fun j => some ⟨j,1,{refund:=some true}⟩,fun j _ => some ⟨j,1,⟨some j,some true⟩⟩⟩
   awareness := fun j => some ⟨j,1,⟨some false,some false⟩⟩
   select := fun j p => if p == .credited then none else if j = 6 then s else none}

def tape (twin : Bool) (day : Day) (s : Option Path) : Input :=
  let start := [event 1 .opened,event 2 (.security 2 2 false),event 3 (.offsetApplied 2 1),
    event 4 (.offsetApplied 2 1),cash 5 2 1 2]
  let more := if twin then [cash 6 4 1 1,cash 7 4 1 1,cash 8 2 4 1,cash 9 1 4 1]
    else [cash 6 4 1 2,cash 8 2 4 1,cash 9 2 4 1]
  let last : Model.Recourse := if twin then ⟨9,7,.refund⟩ else ⟨9,6,.repeatRegress⟩
  ⟨⟨⟨⟨51,1,2,3,4,4,true⟩,day,start ++ more⟩,some 10,
    {rules with reimbursements := [⟨8,6,.repeatRegress⟩,last]}⟩,evidence s,letters⟩

def twin (day := 7) := tape true day none
def single (day := 7) := tape false day (some .repeatRegress)
def post (n : Nat) (day := 7) : Filing := ⟨6,day,2,4,2,n⟩

def legacy (i : Input) (j : Nat) (doc : Option Filing) :=
  (evaluate i).map fun z => z.followUp j doc

def effects (i : Input) (j : Nat) (fs : List Filing) (mode := Mode.checkBalance) :=
  (run i fs).map fun a =>
    let v := a.report j
    (v.regress.chosen,v.filed,v.validFiling mode,v.received,
      v.effect mode .filing1239,v.effect mode .receipt1238)

def inspected (i : Input) (fs : List Filing) :=
  (run i fs).map fun a => a.rows.map fun r =>
    (r.filing,r.spent,r.available,r.problem .journal,r.problem .checkBalance)

def errors (i : Input) (fs : List Filing) :=
  (run i fs).map fun a => (a.errors .checkBalance).map fun r =>
    (r.filing,r.problem .checkBalance)

def amounts (i : Input) (j : Nat) (fs : List Filing) :=
  (run i fs).map fun a =>
    let v := a.report j
    (v.received, (a.answer.accounts j).paid,a.answer.principal.book.remaining,
      v.regress.finding, v.effect .checkBalance .filing1239,v.effect .checkBalance .receipt1238,
      v.effect .checkBalance .proportional,v.effect .checkBalance .fullReceipt,
      v.effect .checkBalance .firstReceipt)

def link (i : Input) (fs : List Filing) (j day o : Nat) :=
  (run i fs).map fun a => (a.fullBefore j day o).map fun x =>
    (x.debt,x.source,x.holder,x.against,x.amount,x.proofRows.map (fun r => r.event.id))

def oldCases : List (String × Input × Nat × Option Filing) :=
  [("FF02",posted 1 1,4,some (file 1 6)),
   ("FF15",pair 1,4,some (file 1)),
   ("FF16",posted 1 1,4,none),
   ("FF20",posted 2 1,4,none),
   ("F01",twin,6,some (post 1)),("F02",single,6,none),
   ("F03",single,6,some (post 1)),("F04",single,6,some (post 2)),
   ("F05",single 8,6,some (post 2)),("F06",single 8,6,none),
   ("F07",single 8,6,some (post 0)),("F08",single 8,6,some {post 1 with day:=6,order:=1}),
   ("F09",single,6,some (post 1 8)),("F10",single 8,6,some {post 1 with byWhom:=2}),
   ("F11",single 8,6,some {post 1 with source:=7}),("F12",single 10,6,some (post 2 10)),
   ("F13",single 8,6,some (post 3))]

end Revision.FilingReview.Tests
