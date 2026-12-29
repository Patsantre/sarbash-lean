import Dogma.SurplusMapBalance
import Dogma.TwoReturnsTests
set_option autoImplicit false
set_option maxHeartbeats 19000000
set_option maxRecDepth 18000

namespace Dogma.Repeat.ReturnBeforeExpense.SurplusMap
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense distinct Unique)
open Inbox.Bases
open TwoReturns (main priorMarks Interpretation)

namespace Trials
open Inbox.Bases.SecondLook.Trials (build pay debit demand packet askQ)
open TwoReturns.Tests (connected worker premature note)

def personalBook := TwoReturns.Tests.atReceipt.book
def byAgent := (worker TwoReturns.Tests.atReceipt).book

def file (j : Nat) (b := byAgent) (v := FilingReview.Reading.receipt1238)
    (rs := [TwoReturns.Tests.after]) (own := 6) (docs := [demand 100]) (ground := some true)
    (more : List Life.Event := []) (extra : List Model.Recourse := []) : Dossier :=
  let es := [pay 10 2 1 115,pay 11 2 1 6,pay 20 4 1 100] ++
    (if own=0 then [] else [pay 28 1 2 own]) ++ more
  let ms := (if own=0 then [] else [debit 28 j .refund]) ++ extra
  ⟨build es ms docs rs (b:=ground),b,packet [],askQ v⟩

def via10 := file 10
def via11 := file 11
def direct := file 11 personalBook
def ask (d : Dossier) (ns : List Note := []) (m := Interpretation.settled)
    (p := PaperTotal.Mode.single) : Request := ⟨d,ns,m,p⟩
def view (ys : List Answer) := ys.map fun y => (y.own,y.entries)
def showAt (d : Dossier) (ns : List Note := []) (m := Interpretation.settled)
    (p := PaperTotal.Mode.single) := view (inspect (ask d ns m p)).conditional
def oldView (d : Dossier) := (TwoReturns.inspect d [] .settled).answers.map fun y =>
  (y.priorPaid,y.priorLeft,y.entries)

def first : List Balance := [⟨10,15,6,9⟩,⟨11,6,0,6⟩]
def second : List Balance := [⟨10,15,0,15⟩,⟨11,6,6,0⟩]
def p55 := TwoReturns.Tests.after
def add (n : Nat) : Cash := {p55 with id:=63,order:=63,amount:=n}
def loose := TwoReturns.Tests.loose
def idx : Note := ⟨loose,.document 1030⟩
def paid (j : Nat) := (inspect (ask (file j))).previous

theorem anotherSurplus :
    (paid 10).events=(paid 11).events ∧
    (paid 10).events.map Life.Event.id=[1,2,10,11,20,28,52,55] ∧
    (paid 10).originals=[debit 28 10 .refund] ∧
    (paid 11).originals=[debit 28 11 .refund] ∧
    oldView via10=[(6,9,[connected])] ∧ oldView via11=[] ∧ oldView direct=[] ∧
    showAt via10=[(first,[connected])] ∧ showAt via11=[(second,[connected])] ∧
    showAt via11 [] .reserved=[(second,[connected])] ∧
    connected.decision=.due 2 1 100 69 ∧ connected.returned=31 ∧
    showAt direct=[(second,[connected])] := by
  repeat' first | apply And.intro | rfl

theorem strictAndAgent :
    (inspect (ask via11)).checked=.error (.history (.primary (.recovery 52 .wrongPersons))) ∧
    (inspect (ask via11)).strictAnswers=[] ∧
    (inspect (ask via11)).role.toOption.isSome=true ∧
    ((paid 11).events.filter fun e => e.id==52)=[pay 52 3 4 100] ∧
    (paid 11).links=[(55,.matched)] ∧
    (inspect (ask direct)).checked.toOption.isSome=true ∧
    view (inspect (ask direct)).strictAnswers=[(second,[connected])] := by
  repeat' first | apply And.intro | rfl

theorem noTwoDeductions :
    (inspect (ask via11)).conditional.map Answer.own=[second] ∧
    (inspect (ask via10)).conditional.map Answer.own=[first] ∧
    (⟨10,15,6,9⟩ : Balance) ∉ second ∧ (⟨11,6,6,0⟩ : Balance) ∉ first ∧
    showAt (file 11 (extra:=[debit 28 10 .refund]))=[] ∧
    showAt (file 11 (extra:=[debit 28 11 .refund]))=[] ∧
    showAt (file 11 (rs:=[{p55 with id:=28}]))=[] ∧
    showAt (file 11 (rs:=[{p55 with source:=11}]))=[] := by
  repeat' first | apply And.intro | rfl | decide


theorem exampleExists :
    ∃ z v, Valid (ask via11) z v ∧ VectorLaw via11 (lots via11 z) second ∧
      ∃ x ∈ (v.result via11).items, x.event.source=20 ∧ Right via11 v x 2 1 100 69 := by
  apply (joint_iff (ask via11) second 20 2 1 100 69).mp
  have eq : view (inspect (ask via11)).conditional=[(second,[connected])] := by rfl
  have k : (second,[connected]) ∈ view (inspect (ask via11)).conditional := by rw [eq]; simp
  obtain ⟨y,g,q⟩ := List.mem_map.mp k
  obtain ⟨a,b⟩ := Prod.mk.inj q
  exact ⟨y,g,a,connected,by rw [b];simp,rfl,rfl⟩

def split (n : Nat) := file 11 (more:=[pay 29 1 2 3,pay 31 1 2 n])
  (extra:=[debit 29 10 .refund,debit 31 10 .refund])
def more11 (n : Nat) := file 11 (own:=3) (more:=[pay 31 1 2 n]) (extra:=[debit 31 11 .refund])
def final20 (n : Nat) := file 11 (rs:=[p55,add n])
def totals (d : Dossier) := (inspect (ask d)).conditional.map fun y =>
  (y.own.map Balance.remaining,y.entries.map Account.decision)

theorem separateBudgets :
    totals (file 11 (own:=0))=[([15,6],[.due 2 1 100 69])] ∧
    totals (file 11 (more:=[pay 31 2 1 7]))=[([15,0,7],[.due 2 1 100 69])] ∧
    totals (split 12)=[([0,0],[.due 2 1 100 69])] ∧ totals (split 13)=[] ∧
    showAt (more11 3)=[(second,[connected])] ∧ showAt (more11 4)=[] ∧
    showAt (file 11 (own:=7))=[] ∧ showAt (file 10 (own:=16))=[] ∧
    totals (final20 69)=[([15,0],[.due 2 1 100 0])] ∧ totals (final20 70)=[] := by
  repeat' first | apply And.intro | rfl

def raw (e : Life.Event) (xs := [debit 28 11 .refund]) (ds := [demand 100])
    (src := pay 11 2 1 6) : Dossier :=
  ⟨build [pay 10 2 1 115,src,pay 20 4 1 100,e] xs ds [p55],byAgent,packet [],askQ⟩
def r28 := pay 28 1 2 6

theorem forged :
    showAt (raw r28)=[(second,[connected])] ∧
    showAt (raw r28 [])=[] ∧ showAt (raw r28 [debit 28 11 .repeatRegress])=[] ∧
    showAt (file 20)=[] ∧ showAt (file 999)=[] ∧
    showAt (raw (pay 28 3 2 6))=[] ∧ showAt (raw (pay 28 1 3 6))=[] ∧
    showAt (raw (pay 28 1 2 6 3))=[] ∧ showAt (raw (pay 28 1 2 0))=[] ∧
    showAt (raw {r28 with debt:=18})=[] ∧
    showAt (raw r28 (src:=pay 11 3 1 6))=[] ∧
    showAt (file 11 (ground:=none))=[] ∧ showAt (file 11 (ground:=some false))=[] := by
  repeat' first | apply And.intro | rfl

def prematureOwn : Dossier :=
  ⟨build [pay 10 2 1 115,pay 11 1 2 6,pay 12 2 1 6,pay 20 4 1 100]
    [debit 11 12 .refund] [demand 100] [p55],byAgent,packet [],askQ⟩
def position (pos : Nat) := raw {r28 with order:=pos}
def extraDebit (key : Nat) :=
  let b := {byAgent with lots:=byAgent.lots.map (fun l => {l with amount:=106}),
                         other:=[⟨key,⟨1,27⟩,3,302,6⟩]}
  file 11 b
def paperNumber (key : Nat) :=
  file 11 {byAgent with papers:=byAgent.papers.map (fun t => {t with id:=key}),
                        rows:=byAgent.rows.map (fun r => {r with authority:=some key})}

theorem clockAndNumbers :
    showAt prematureOwn=[] ∧ showAt (position 20)=[] ∧ showAt (position 30)=[] ∧
    showAt (position 51)=[(second,[connected])] ∧ showAt (position 52)=[] ∧
    showAt (position 53)=[] ∧ showAt (position 91)=[] ∧
    showAt (file 11 (more:=[pay 27 1 2 3]) (extra:=[debit 27 10 .refund]))=[] ∧
    showAt (raw r28 (ds:=[{demand 100 with key:=28}]))=[] ∧
    showAt (raw r28 (ds:=[demand 100,demand 100]))=[] ∧
    showAt (extraDebit 1000)=[(second,[connected])] ∧
    showAt (extraDebit 28)=[] ∧ showAt (paperNumber 55)=[] ∧ showAt (paperNumber 28)=[] ∧
    showAt (file 11 (rs:=[{p55 with order:=91}]))=[] ∧
    showAt (file 11 (rs:=[{p55 with id:=52}]))=[] ∧
    showAt (file 11 (rs:=[{p55 with payer:=3}]))=[] ∧
    showAt (file 11 (rs:=[{p55 with payee:=3}]))=[] := by
  repeat' first | apply And.intro | rfl

def earlier := file 11 byAgent .filing1239 [premature]
def placeholder := file 11 byAgent .filing1239 [loose]
def emptyBook : ReimbursementCost.Book := ⟨[],[],[],[]⟩
def filed := file 11 emptyBook .filing1239 [premature]

theorem readings :
    showAt earlier [note]=[(second,[connected])] ∧
    showAt (file 11 byAgent .receipt1238 [premature]) [note]=[] ∧
    showAt earlier []=[] ∧ showAt earlier [⟨{premature with amount:=32},note.link⟩]=[] ∧
    showAt earlier [⟨premature,.receipt 52⟩]=[] ∧ showAt earlier [note,note]=[] ∧
    showAt placeholder [idx] .reserved=[(second,[connected])] ∧
    showAt placeholder [idx] .settled=[] ∧
    showAt filed [note] .reserved=[(second,[TwoReturns.Tests.offered])] ∧
    showAt filed [note] .settled=[] ∧
    (inspect (ask filed [note] .reserved)).strictAnswers=[] ∧
    (inspect (ask filed [note] .reserved)).checked=.error (.history (.payment ⟨35,20,.noReceipt⟩)) := by
  repeat' first | apply And.intro | rfl

def twoDocs := [demand 41,demand 59 20 32]
def pair (m : PaperTotal.Measure) (r := PaperTotal.Relation.addition 41) : PaperTotal.Mode :=
  .paired ⟨20,demand 41,demand 59 20 32,r,m⟩
def two := file 11 byAgent .filing1239 (docs:=twoDocs)
def decisions (m : PaperTotal.Mode) :=
  (inspect (ask two [] .settled m)).conditional.map fun y => y.entries.map Account.decision

theorem documents :
    (inspect (ask two [] .settled (pair .combined))).request.file.prior.documents=twoDocs ∧
    decisions .single=[] ∧ decisions (pair .combined)=[[.due 2 1 100 69]] ∧
    decisions (pair (.withinOne 1030))=[[.due 2 1 41 10]] ∧
    decisions (pair (.withinOne 1032))=[[.due 2 1 59 28]] ∧
    decisions (pair .combined (.addition 40))=[] ∧ decisions (pair .combined .unknown)=[] ∧
    totals (file 11 byAgent .filing1239 [] (docs:=twoDocs))=[([15,0],[.partialFiling])] ∧
    totals (file 11 byAgent .receipt1238 (docs:=twoDocs))=[([15,0],[.due 2 1 100 69])] := by
  repeat' first | apply And.intro | rfl


def part (n : Nat) (j := 20) (kind := Inbox.Only.What.restitution) : Inbox.Only.Part :=
  ⟨j,2,1,kind,n⟩
def question (ps : List Inbox.Only.Part) (mode := Inbox.Only.Rule.exclusive) :=
  (inspect (ask via11)).conditional.map fun y => Inbox.Only.together mode y.result ps

theorem limits :
    question [part 34,part 35]=[true] ∧ question [part 35,part 35]=[false] ∧
    question [part 69]=[true] ∧ question [part 70]=[false] ∧
    question [part 15 10]=[false] ∧ question [part 6 11]=[false] ∧
    question [part 69 20 .substituteLosses]=[false] ∧
    question [part 69 20 .substituteLosses] .object=[false] := by
  repeat' first | apply And.intro | rfl

def a35 : Cash := {premature with settledBy:=51}
def b60 : Cash := ⟨60,17,1,60,25,52,1,2,28⟩
def mix (v : FilingReview.Reading) (rs : List Cash) (full := false) : Dossier :=
  let ds := [demand 37] ++ if full then [demand 63 25 32] else []
  let q := build [pay 10 2 1 115,pay 11 2 1 6,pay 20 4 1 37,pay 25 4 1 63,pay 28 1 2 6]
    [debit 28 11 .refund] ds rs
  let b := {personalBook with rows:=[⟨1,⟨52,52,17,2,4,2,63,25,.repeatRegress⟩,302,none⟩]}
  ⟨q,b,packet [],askQ v (unit:=.together) (ids:=[20,25])⟩
def mixed (v : FilingReview.Reading) (rs : List Cash) (ns : List Note) (full := false) :=
  (inspect (ask (mix v rs full) ns .reserved)).conditional.map fun y =>
    (y.own,y.entries.map Account.decision)
def index35 : List Note := [⟨a35,.document 1030⟩]

theorem cannotMix :
    mixed .filing1239 [a35] index35=[(second,[.due 2 1 37 6,.unproved])] ∧
    mixed .receipt1238 [b60] []=[(second,[.pending,.due 2 1 63 35])] ∧
    mixed .filing1239 [a35,b60] index35=[] ∧
    mixed .receipt1238 [a35,b60] index35=[] ∧
    mixed .filing1239 [a35,b60] index35 true=[(second,[.due 2 1 37 6,.due 2 1 63 35])] := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Repeat.ReturnBeforeExpense.SurplusMap
