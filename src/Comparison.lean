import Regression



set_option autoImplicit false
namespace Revision.Comparison
open Life Life.Ledger Mixed

structure Case where
  label : String
  story : Model.Input
  evidence : Evidence
  source : EventId
  path : Path
  pick : Option Path
  filing : Option Filing := none

def Case.input (t : Case) : Input :=
  {story := t.story
   evidence := {t.evidence with select := fun j k =>
     if j == t.source && k == t.path.pool then t.pick else none}}

def Case.line (t : Case) (a : Answer) :=
  let x := a.explain t.source t.path
  (a.principal.book.remaining,x.proposed,x.problem,x.chosen,x.finding,
    if t.path == .repeatRegress then some (a.followUp t.source t.filing) else none)

def formatLine {α : Type} [Repr α] (x : α) : String :=
  ((repr x).pretty 65536).replace "\n" " " |>.replace "\t" " "

def Case.old (t : Case) := formatLine ((evaluate t.input).map t.line)

def rules : Model.Rules :=
  {release := .establishedUnlessDeclined, afterRefusal := .residual,
   wording := .contextual, priority := .unresolved, contractualConsent := true,
   reading := Surety.contextual, funds := .ownExpense, offsetBy := .counterparty}

def tick (n : Nat) (f : Fact) : Event := ⟨n,17,1,n,f⟩
def oneDay (es : List Event) (marks : List Model.Recourse) : Model.Input :=
  ⟨⟨⟨17,1,2,3,4,1,true⟩,1,tick 1 .opened :: tick 2 (.security 2 1 false) :: es⟩,some 1,
    {rules with reimbursements := marks}⟩

def early (g : E.Grounds) : Evidence :=
  {facts := ⟨fun _ => some ⟨1,0,g⟩, fun _ _ => some ⟨1,80,⟨some 1,some true⟩⟩⟩
   awareness := fun _ => some ⟨1,0,⟨some false,some false⟩⟩}

def credit (name : String) (x : Option Bool) : Case :=
  ⟨name,oneDay [tick 3 (.paid 4 1 2 1),tick 4 (.paid 2 4 2 1)] [⟨4,3,.suretyRight⟩],
   early {surety := x},3,.suretyRight,some .suretyRight,none⟩

def g05 (pick : Option Path := some .suretyRight) : Case :=
  ⟨"G05-FF01",oneDay [tick 3 (.paid 2 1 2 1),tick 4 (.paid 4 1 2 1),tick 5 (.paid 2 4 2 1)]
    [⟨5,4,.repeatRegress⟩],early {refund := some true},4,.repeatRegress,pick,none⟩

def pair (name : String) (n : Nat) (paid := 0) (filing : Option Filing := none)
    (pick : Option Path := some .repeatRegress) (pos := 5) : Case :=
  let b := Compare.D.pairZ n n n n
  let withReceipt := {b with
    raw := {b.raw with events := b.raw.events ++ [⟨5,7,4,pos,.paid 2 4 2 paid⟩]}
    rules := {b.rules with reimbursements := [⟨5,4,.repeatRegress⟩]}}
  let e : Evidence :=
    { facts := ⟨fun _ => some ⟨4,4,{refund := some true}⟩,
                fun _ _ => some ⟨4,4,⟨some 4,some true⟩⟩⟩
      awareness := fun _ => some ⟨4,4,⟨some false,some false⟩⟩ }
  ⟨name,if paid = 0 then b else withReceipt,e,4,.repeatRegress,pick,filing⟩

def more (name : String) (ids : List Nat) : Case :=
  let t := pair name 1 1
  let b := t.story
  {t with story := {b with
    raw := {b.raw with events := b.raw.events ++ [⟨6,7,4,6,.paid 1 2 2 1⟩]}
    rules := {b.rules with reimbursements := b.rules.reimbursements ++ ids.map (fun j => ⟨6,j,.refund⟩)}}}

def file (amount : Nat) (order := 5) : Filing := ⟨4,4,order,4,2,amount⟩

def comparisons : List Case :=
  [credit "G01-unknown" none,credit "G01-excluded" (some false),
   credit "G01-supported" (some true),pair "G02-before" 1 1,
   more "G02-ref4" [4],more "G02-ref5" [5],more "G02-ref3" [3],more "G02-unmarked" [],
   pair "G03-choice" 1,pair "G03-filing" 1 0 (some (file 1)) none,
   pair "G03-both" 1 0 (some (file 1)),pair "G04-one" 2 0 (some (file 1)),
   pair "G04-two" 2 0 (some (file 2)),pair "G04-zero" 1 1 (some (file 1 6)),
   pair "G04-before" 2 1 (some (file 2)) (pos := 6),g05,
   {g05 none with label := "G05-free"},{g05 (some .repeatRegress) with label := "G05-good"}]

end Revision.Comparison
