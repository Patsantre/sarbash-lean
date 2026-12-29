import Dogma.LaterReceiptsRefusal
import Dogma.ActiveLoanTests
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.Tests
open Receipt Trial Redress

def atPos (n : Nat) : Moment := ⟨1,n⟩
def file (u : Nat) : File := {Checks.f with cut := atPos u}
def paid (k n t : Nat) : Entry :=
  ⟨pay k n t,⟨some (ask k t),none,true⟩,none⟩
def reply (k n t : Nat) : Reply := ⟨⟨8,k,20,10,atPos t⟩,some n,false,none⟩
def a := paid 2 37 2
def b := paid 3 43 4
def firstAt (t : Nat) := {a with answer := some (reply 2 37 t)}
def last := {b with answer := some (reply 3 43 6)}
def pairAt (t : Nat) := [firstAt t,last]

theorem reproduce :
    Active.readAt (file 6) [firstAt 5] = some ⟨primary,43,false⟩ ∧
    Active.readAt (file 6) [last] = some ⟨primary,37,false⟩ ∧
    (one (file 6) [a.paid] last).map (fun r => (r.duty.state.after.openAmount,r.seen.signed)) =
      some (0,true) ∧
    (one (file 6) [] (firstAt 5)).map (fun r => (r.seen.signed,timely r [last])) =
      some (true,false) ∧
    run (file 6) [] (pairAt 5) = none ∧
    Active.readAt (file 6) (pairAt 5) = none ∧
    Active.readAt (file 6) (pairAt 3) = some ⟨primary,0,false⟩ ∧
    readAt .atReceipt ⟨file 6,pairAt 5,[]⟩ = some ⟨primary,0,false⟩ ∧
    readAt .atReceipt ⟨file 6,pairAt 3,[]⟩ = Active.readAt (file 6) (pairAt 3) := by
  repeat' first | apply And.intro | rfl

def firstLine : Line := ⟨2,37,none⟩
def lastLine : Line := ⟨3,43,none⟩
def sheet (id moment amount : Nat) (ls : List Line) : Sheet :=
  ⟨id,7,8,20,10,atPos moment,amount,ls⟩
def s := sheet 81 5 37 [firstLine]
def t := sheet 82 6 43 [lastLine]
def joint := sheet 83 6 80 [firstLine,lastLine]
def tape (cut : Nat) (ss : List Sheet) : Ledger := ⟨file cut,[a,b],ss⟩

def detail (l : Ledger) (v := Later.When.atReceipt) :=
  (register l).map fun x =>
    let z := status v l x
    (z.left,z.confirm,(l.entries.zip x.reports).map fun p =>
      (p.1.paid.uid,(pending v l x.base p.1 p.2).signed))
def showAt (cut : Nat) (ss : List Sheet) := detail (tape cut ss)
def neither := some (0,true,[(2,true),(3,true)])
def onlyFirst := some (0,true,[(2,false),(3,true)])
def onlyLast := some (0,true,[(2,true),(3,false)])
def both := some (0,false,[(2,false),(3,false)])

theorem delayed :
    detail ⟨file 4,pairAt 5,[]⟩ = neither ∧
    detail ⟨file 5,pairAt 5,[]⟩ = onlyFirst ∧
    detail ⟨file 6,pairAt 5,[]⟩ = both ∧
    showAt 4 [s,t] = neither ∧ showAt 5 [s,t] = onlyFirst ∧ showAt 6 [s,t] = both ∧
    showAt 5 [t,s] = onlyFirst ∧ showAt 6 [t,s] = both ∧
    showAt 5 [{s with time:=atPos 6},{t with time:=atPos 5}] = onlyLast ∧
    showAt 6 [{s with time:=atPos 6},{t with time:=atPos 5}] = both ∧
    showAt 3 [s,t] = none ∧
    readAt .atReceipt ⟨file 3,[a],[s,t]⟩ = some ⟨primary,43,true⟩ ∧
    showAt 6 [{s with time:=atPos 3},t] = both ∧
    readAt .atReceipt (tape 6 [{s with time:=atPos 3},t]) =
      Active.readAt (file 6) (pairAt 3) := by
  repeat' first | apply And.intro | rfl

def changed (ss : List Sheet) : Ledger := ⟨file 6,[paid 2 29 2,paid 3 51 4],ss⟩
def alt := sheet 84 6 80 [⟨3,51,none⟩,⟨2,29,none⟩]
def swapped := sheet 83 6 80 [⟨2,43,none⟩,⟨3,37,none⟩]

theorem grouped :
    showAt 5 [joint] = neither ∧ showAt 6 [joint] = both ∧
    showAt 6 [{joint with lines:=[lastLine,firstLine]}] = both ∧
    detail (changed [alt]) = both ∧ detail (changed [joint]) = neither ∧
    showAt 6 [alt] = neither ∧ showAt 6 [swapped] = neither ∧
    showAt 6 [{joint with face:=79}] = neither ∧
    showAt 6 [{joint with time:=atPos 3}] = neither ∧
    showAt 6 [sheet 81 5 74 [firstLine,firstLine]] = neither ∧
    showAt 6 [sheet 81 5 80 [firstLine,⟨9,43,none⟩]] = neither ∧
    showAt 6 [sheet 81 5 80 [⟨2,80,none⟩]] = neither ∧
    showAt 6 [s,joint] = none ∧ showAt 6 [joint,joint] = none ∧
    showAt 6 [s,{t with number:=81}] = none ∧ showAt 5 [s,{t with number:=81}] = onlyFirst ∧
    detail ⟨file 6,[a,a],[]⟩ = none ∧ detail ⟨file 6,[a,paid 3 44 4],[]⟩ = none := by
  repeat' first | apply And.intro | rfl

def lateAsk := {a with papers := {a.papers with request := some (ask 2 3)}}
def wrongAsk := {a with papers := {a.papers with request := some {ask 2 2 with sender:=11}}}
def unrelated := {a with papers := {a.papers with request := some (ask 3 2)}}
def wrongPayment := {a with paid:={a.paid with what:={a.paid.what with recipient:=21}}}

theorem direction :
    showAt 6 [{s with sender:=21},t] = onlyLast ∧
    showAt 6 [{s with recipient:=11},t] = onlyLast ∧
    showAt 6 [{s with debt:=9},t] = onlyLast ∧
    showAt 6 [{s with deal:=9},t] = onlyLast ∧
    showAt 6 [{s with time:=atPos 1},t] = onlyLast ∧
    showAt 6 [sheet 81 5 37 [⟨2,37,some 6⟩],t] = onlyLast ∧
    detail ⟨file 6,[wrongPayment,b],[joint]⟩ = none ∧
    detail ⟨file 6,[unrelated,b],[t]⟩ = both ∧
    detail ⟨file 6,[wrongAsk,b],[t]⟩ = both ∧
    detail ⟨file 6,[lateAsk,b],[t]⟩ .atReceipt = both ∧
    detail ⟨file 6,[lateAsk,b],[t]⟩ .ongoing = onlyLast ∧
    detail ⟨file 6,[lateAsk,b],[t,s]⟩ .ongoing = both := by
  repeat' first | apply And.intro | rfl

def endorsed := Checks.submit 2 37 2 6 37 5
def duplicate := Checks.submit 3 43 4 6 43 6
def other := Checks.submit 3 43 4 7 43 6
def lose := {endorsed with papers:=⟨some (ask 2 2),some paper,false⟩,answer:=none}
def originalOnly := {endorsed with answer:=some ⟨(reply 2 37 5).address,none,false,some ⟨6,true,none⟩⟩}
def onPaper := sheet 81 6 37 [⟨2,37,some 6⟩]

theorem originals :
    detail ⟨file 6,[endorsed,other],[]⟩ = both ∧
    detail ⟨file 6,[endorsed,duplicate],[]⟩ = none ∧
    detail ⟨file 6,[originalOnly,last],[s]⟩ = onlyLast ∧
    detail ⟨file 6,[originalOnly,last],[onPaper]⟩ = both ∧
    detail ⟨file 6,[originalOnly,last],[{onPaper with number:=6}]⟩ = none ∧
    detail ⟨file 6,[lose,last],[onPaper]⟩ = some (0,true,[(2,false),(3,false)]) ∧
    detail ⟨file 6,[{lose with answer:=some {reply 2 37 5 with lossMark:=true}},last],[]⟩ = both ∧
    detail ⟨file 6,[Checks.submit 2 37 2 6 80 5,last],[]⟩ = onlyLast := by
  repeat' first | apply And.intro | rfl


def hundred (u : Nat) : File :=
  {file u with deal := {start with terms:=some {stated with what:={stated.what with authorized:=100}},
                                   issue:=out 100}}
def deny (k pos : Nat) (act := Action.issue) (orig : Option Key := none) : Protest :=
  ⟨⟨⟨8,k,20,10,atPos pos⟩,act⟩,orig,none⟩
def old := deny 2 3
def newer := deny 3 5
def proposal : Offer :=
  ⟨pay 3 63 4,1,[⟨.term,1⟩],true,true,
    {separable:=true,together:=false,inconvenience:=true,provisions:=[]},
    none,⟨some (ask 3 4),none,true⟩,none,none⟩
def own := {proposal with protest:=some newer}
def facts (u : Nat) (o : Offer) (p := some old) (ss : List Sheet := []) (e := a) : Input :=
  ⟨⟨hundred u,[e],ss⟩,p,some o⟩
def see (w : Scope) (i : Input) (v := Later.When.atReceipt) (c := Cause.general) :=
  (evaluate v w c i).map fun r =>
    (r.account.left,r.account.confirm,r.previous,r.fresh,r.creditorLate,r.protectedPart)
def full : Option Delay.Part := some ⟨37,100⟩
def previousOnly := some (63,true,true,false,false,(none : Option Delay.Part))
def byPrevious := some (63,true,true,false,true,full)
def byCurrent := some (63,true,false,true,true,full)
def byBoth := some (63,true,true,true,true,full)
def cleared := some (63,false,false,false,false,(none : Option Delay.Part))
def unproved := some (63,true,false,false,false,(none : Option Delay.Part))

theorem divide :
    see .own (facts 3 proposal) = previousOnly ∧
    see .carry (facts 3 proposal) = previousOnly ∧
    see .own (facts 4 proposal) = previousOnly ∧
    see .carry (facts 4 proposal) = byPrevious ∧
    see .carry {facts 6 proposal with offer:=none} = previousOnly ∧
    see .own (facts 4 own none) = unproved ∧
    see .own (facts 5 own none) = byCurrent ∧
    see .carry (facts 5 own none) = byCurrent ∧
    see .own (facts 5 own) = byBoth ∧
    see .carry (facts 5 own) = byBoth ∧
    see .carry (facts 6 proposal none) = unproved ∧
    see .carry (facts 6 proposal (some (deny 2 5))) = previousOnly ∧
    see .carry (facts 6 proposal (some (deny 2 1))) = unproved ∧
    see .carry (facts 6 proposal (some (deny 9 3))) = unproved ∧
    see .carry (facts 6 proposal (some (deny 2 3 .handBack))) = unproved := by
  repeat' first | apply And.intro | rfl

def corrected := {own with reply:=some (reply 3 63 6)}
def stopped := {old with lifted:=some (atPos 6)}

theorem stops :
    see .carry (facts 4 proposal (some old) [s]) = byPrevious ∧
    see .carry (facts 5 proposal (some old) [s]) = cleared ∧
    see .carry (facts 5 proposal (some old) [{s with face:=38}]) = byPrevious ∧
    see .carry (facts 5 proposal (some old) [] (firstAt 5)) = cleared ∧
    see .carry (facts 5 own (some old) [s]) = some (63,false,false,true,true,full) ∧
    see .own (facts 5 corrected) = byBoth ∧
    see .own (facts 6 corrected) = previousOnly ∧
    see .carry (facts 6 corrected) = byPrevious ∧
    see .carry (facts 6 corrected (some old) [s]) = cleared ∧
    see .own (facts 6 {own with reply:=some (reply 3 62 6)}) = byBoth ∧
    see .own (facts 6 {own with reply:=some (reply 2 37 6)}) = byBoth ∧
    see .own (facts 6 {own with protest:=some {newer with lifted:=some (atPos 6)}}) = previousOnly ∧
    see .carry (facts 5 proposal (some stopped)) = byPrevious ∧
    see .carry (facts 6 proposal (some stopped)) = unproved ∧
    see .carry (facts 6 {own with ended:=some (atPos 6)}) = previousOnly ∧
    see .carry {facts 6 own with ledger:=⟨hundred 6,[a,paid 3 63 4],[]⟩} =
      some (0,true,true,false,false,none) := by
  repeat' first | apply And.intro | rfl

def smaller := {own with act:=pay 3 31 4}
def scheduled := {smaller with policy:={smaller.policy with provisions:=[⟨.terms,8,some 1,some 31⟩]}}
def coveredUnit (o : Offer) (n : Nat) :=
  ((evaluate .atReceipt .carry .general (facts 5 o)).bind Result.protectedPart).any (·.covers n)

theorem range :
    coveredUnit own 36 = false ∧ coveredUnit own 37 = true ∧
    coveredUnit own 99 = true ∧ coveredUnit own 100 = false ∧
    see .carry (facts 5 smaller) = previousOnly ∧
    see .carry (facts 5 scheduled) = some (63,true,true,true,true,some ⟨37,68⟩) ∧
    coveredUnit scheduled 67 = true ∧ coveredUnit scheduled 68 = false ∧
    see .carry (facts 5 {own with act:=pay 3 64 4}) = previousOnly ∧
    see .carry (facts 5 {own with act:=pay 2 63 4}) = previousOnly ∧
    see .carry (facts 5 {own with act:=pay 8 63 4}) = previousOnly ∧
    see .carry (facts 5 {own with act:=pay 3 63 2}) = previousOnly ∧
    see .carry (facts 5 {own with site:=2}) = previousOnly ∧
    see .carry (facts 5 {own with correctTime:=false}) = previousOnly ∧
    see .carry (facts 5 {own with ready:=false}) = some (63,true,true,true,false,none) ∧
    see .carry (facts 5 {own with ready:=false}) .atReceipt .special =
      some (63,true,true,true,true,none) := by
  repeat' first | apply And.intro | rfl

def wrong (p : Protest) := {p with denial:={p.denial with address:={p.denial.address with sender:=21}}}
def doc (act : Action) (can : Bool) (id := 6) : Offer :=
  {own with papers:=⟨some (ask 3 4),some paper,can⟩,protest:=some (deny 3 5 act (some id))}

theorem bindPeople :
    see .own (facts 6 {own with protest:=some (wrong newer)} none) = unproved ∧
    see .carry (facts 6 proposal (some (wrong old))) = unproved ∧
    see .own (facts 6 {own with protest:=some (deny 2 5)} none) = unproved ∧
    see .own (facts 6 {own with protest:=some (deny 3 3)} none) = unproved ∧
    see .own (facts 6 {own with papers:=⟨some (ask 2 4),none,true⟩} none) = unproved ∧
    see .own (facts 6 {own with papers:=⟨some (ask 3 0),none,true⟩} none) = unproved ∧
    see .own (facts 6 {own with papers:=⟨some (ask 3 5),none,true⟩} none) = unproved ∧
    see .carry (facts 6 proposal (some old) [] wrongAsk) = cleared ∧
    see .carry (facts 6 proposal (some old) [] lateAsk) = cleared ∧
    see .carry (facts 6 proposal (some old) [] lateAsk) .ongoing = byPrevious ∧
    see .carry (facts 6 proposal (some (deny 2 2)) [] lateAsk) .ongoing = unproved ∧
    see .own (facts 6 (doc .handBack true) none) = byCurrent ∧
    see .own (facts 6 (doc .handBack false) none) = unproved ∧
    see .own (facts 6 (doc .handBack true 7) none) = unproved ∧
    see .own (facts 6 (doc .explain false) none) = byCurrent ∧
    see .own (facts 6 (doc .explain true) none) = unproved ∧
    see .own (facts 6 (doc .handBack true) none [] endorsed) = cleared ∧
    see .carry (facts 6 proposal (some (deny 2 3 .explain (some 6))) [onPaper] lose) = byPrevious := by
  repeat' first | apply And.intro | rfl


def totals (l : Ledger) :=
  (register l).map fun x =>
    let rows := l.entries.zip x.reports
    (amountOf (testified l x.base) rows,amountOf (fun p => !testified l x.base p) rows,
      (status .atReceipt l x).left)

def paperOnly := {endorsed with papers:=⟨none,some paper,true⟩,answer:=none}
def noLoan := {hundred 6 with deal:={start with terms:=none}}
def wrongSheet (n : Nat) := {s with lines:=[⟨2,n,none⟩],face:=n}
def atSecond := {proposal with papers:=⟨none,some paper,true⟩}
def forged := {newer with denial:={newer.denial with address:={newer.denial.address with debt:=9}}}




theorem challenge :
    totals ⟨file 6,[endorsed,last],[onPaper,t]⟩ = some (80,0,0) ∧
    totals ⟨file 6,[firstAt 5,b],[s]⟩ = some (37,43,0) ∧
    totals (tape 6 [joint]) = some (80,0,0) ∧
    totals (tape 6 [swapped]) = some (0,80,0) ∧
    totals (tape 6 [s,{s with number:=91}]) = none ∧
    cashAt (file 6) [a.paid,b.paid] = some (primary,0) ∧
    cashAt (file 6) [a.paid,a.paid] = none ∧
    totals ⟨hundred 6,[],[s,joint]⟩ = some (0,0,100) ∧
    readAt .atReceipt ⟨noLoan,[endorsed,last],[joint]⟩ = none ∧
    evaluate .ongoing .carry .special ⟨⟨noLoan,[],[s]⟩,some old,some own⟩ = none ∧
    see .carry (facts 6 atSecond none) = unproved ∧
    see .carry (facts 6 proposal none [] paperOnly) = unproved ∧
    see .carry (facts 6 proposal (some (deny 2 3 .issue (some 6))) [] paperOnly) = unproved ∧
    see .carry (facts 6 {own with protest:=some forged} none) = unproved ∧
    see .carry (facts 6 proposal (some old) [wrongSheet 63]) = byPrevious ∧
    see .carry (facts 6 proposal (some old) [t]) = byPrevious ∧
    see .carry (facts 6 own (some old) [t]) = byBoth ∧
    see .carry {facts 6 own with ledger:=⟨hundred 6,[a,paid 9 1 6],[]⟩} =
      some (62,true,true,false,false,none) := by
  repeat' first | apply And.intro | rfl

end Dogma.Bilateral.History.Papers.LaterReceipts.Tests
