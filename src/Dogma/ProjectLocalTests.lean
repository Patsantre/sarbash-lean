import Dogma.ProjectLocal
import Dogma.OffsetRecourse
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 15000
namespace Dogma.Plural.Against.Timeline.Specific.Tests
open Against.Trials (work hired priorFee cut)
open Timeline.Tests (loan query)
open Passive

def same (s := Speaker.borrower) (p := 7) (j := 4) (extra : Option Deal := some 19) : Folder :=
  let a := work 1200 s
  let w := {hired with priceKey:=p,job:={hired.job with key:=j},delivered:={hired.delivered with what:={hired.delivered.what with forKey:=j}}}
  let n := a.said
  let y := match s with
    | .borrower => {n.what with active:=p}
    | .lender => {n.what with passive:=p}
  let f := priorFee 300
  let b := {a with price:={a.price with b:=w.debt},said:={n with what:=y}}
  let z := query b [{f with what:={f.what with which:=p}},loan 2 200]
  ⟨{z with work:=w},extra⟩

def figure (q : Folder) :=
  match examine q with
  | .ok (some z) => some (z.debt.due,z.works.openAmount,z.extinguished,z.paidOnLoan,z.paidOnWork)
  | _ => none

def right := some (100,0,900,200,300)
def exampleA := same .borrower
def exampleB := same .lender 7 4 (some 17)
def later (m : Nat) : Folder :=
  let q := exampleA.body
  let e := loan 4 m
  {exampleA with body:={q with es:=q.es++[{e with uid:=13}]}}

theorem sameKey :
    exampleA.body.work.matchesCase exampleA.body.a=true ∧
    run exampleA.body=none ∧
    figure exampleA=right ∧ figure exampleB=right ∧
    examine (same .borrower 9 4 none)=.error .missing ∧ examine (same .lender 9 4 none)=.error .missing ∧
    figure (same .borrower 9 4 (some 19))=right ∧ figure (same .lender 9 4 (some 17))=right ∧
    examine (same .borrower 9 7 none)=.error .missing ∧ examine (same .lender 9 7 none)=.error .missing ∧
    figure (same .borrower 9 7 (some 19))=right ∧ figure (same .lender 9 7 (some 17))=right ∧
    figure (later 100)=some (0,0,900,300,300) ∧
    figure (later 101)=some (0,0,900,301,300) ∧
    examine {exampleA with other:=none}=.error .missing ∧
    examine {exampleA with other:=some 17}=.error .wrong ∧
    examine {exampleB with other:=some 19}=.error .wrong ∧
    examine (same .borrower 7 7)=.ok none := by
  repeat' first | apply And.intro | rfl

def noMoney (s := Speaker.borrower) : Folder :=
  let a := if s=.borrower then exampleA else exampleB
  {a with body:={a.body with es:=[]}}
def asCash (q : Folder) :=
  match asPaid q .yes .ordinary with
  | .ok (some e) => some (e.b.file.key,e.steps.map (fun (a : Step) => a.what.which),e.payer)
  | _ => none
def altered (deal : Deal) (j : Key) : Folder :=
  let q := exampleA.body
  let p := priorFee 300
  {exampleA with body:={q with es:=[{p with deal:=deal,what:={p.what with which:=j}},loan 2 200]}}
theorem distinctCash :
    figure (noMoney .borrower)=some (0,0,1200,0,0) ∧
    figure (noMoney .lender)=some (0,0,1200,0,0) ∧
    asCash (noMoney .borrower)=some (7,[7],10) ∧
    asCash (noMoney .lender)=some (7,[7],10) ∧
    (noMoney .borrower).body.es=[] ∧ (noMoney .lender).body.es=[] ∧
    figure (altered 18 7)=some (0,200,1000,200,0) ∧
    figure (altered 19 19)=some (0,200,1000,200,0) ∧
    figure (altered 19 7)=right := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Against.Timeline.Specific.Tests
