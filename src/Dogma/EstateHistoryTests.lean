import Dogma.EstateHistoryEstate
import Dogma.EstateResidualTests
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000

namespace Dogma.Personal.Transfer.Heirs.History.Tests
open Single.Tests (atStart atEnd rates)
open Dogma.Personal.Transfer.Heirs.Tests (x c file)
open Residual.Tests (first small eight)

def zero := file 0 0
def forty := file 15 25
def sixty := file 15 45
def unknown := {zero with rows := [], complete := .unknown}
def base : Input :=
  ⟨c,⟨x.file,rates⟩,none,1,⟨forty.event,⟨.yes,.no,.no⟩,⟨1,4⟩⟩,atStart,atStart,[],[],[],.yes⟩
def one := {base with direct := [first]}
def oldCash (n : Nat) := {Single.Tests.cash n with uid := 61}
def here (n : Nat) : Input := {base with
  cover := {c with spent := n}, cut := ⟨3,4⟩, book := [(7,oldCash n)],
  entries := [Single.record x (oldCash n) n]}
def once := here 1
def last : Moment := ⟨3,5⟩
def pay (n : Nat) := {Single.Tests.cash n with time := last}
def askQty (h : Input) := (ask h).map Promise.Suit.qty
def run (h : Input) (n : Nat) (f := forty) :=
  (payment h f last 7 (pay n)).map fun y =>
    (y.2.held,y.2.successor.units,y.1.excessP,acquired h y.2,estate f)
def oldRun (h : Input) (f : File) (n : Nat) :=
  (Residual.payment h.cover x rates h.cut last (pay n) f h.direct).map fun y =>
    (y.2.held,y.2.successor.units,y.1.excessP,h.cover.spent + y.2.successor.units)



theorem reproduced :
    oldRun once forty 50 = some (0,50,0,51) ∧ oldRun once zero 50 = some (0,50,0,51) ∧
    Residual.openCase once.cover {x with due := 49} once.cut forty [] = none ∧
    books once = true ∧ prior once = ⟨1,0⟩ ∧ askQty once = some 49 ∧
    run once 50 = some (0,49,1,50,40) ∧ run once 50 zero = some (0,49,1,50,0) ∧
    run once 49 = some (0,49,0,50,40) ∧ run once 51 = some (0,49,2,50,40) ∧
    run once 23 = some (26,23,0,24,40) ∧ run once 0 = none := by
  repeat' first | apply And.intro | rfl

theorem noFifty (f t k e w z) (ok : payment once f t k e = some (w,z)) :
    z.successor.units ≤ 49 ∧ z.successor.units ≠ 50 ∧
    (e.what.units = 50 → 1 ≤ w.excessP) := by
  have step := (onFile ..).mp ok
  have s := (singleCapital _ _ _ _ _ _ _ step.2 (by intro h; cases h)).1
  change 0 + 1 + z.successor.units + z.held = 50 at s
  have eq := (conserved _ _ _ _ _ _ _ step.2).2.2.2.2.1
  omega



example : Residual.Tests.request small = some 49 := Residual.Tests.amounts.1
example : Residual.Tests.request small [] = none := Residual.Tests.errors.1
example : Heirs.Tests.ask zero = some 50 := Heirs.Tests.notLimited.1

theorem regression :
    askQty base = some 50 ∧ run base 50 zero = some (0,50,0,50,0) ∧
    run base 50 forty = some (0,50,0,50,40) ∧ run base 50 sixty = some (0,50,0,50,60) ∧
    askQty one = some 49 ∧ run one 50 small = some (0,49,1,49,9) ∧
    run one 50 Residual.Tests.large = some (0,49,1,49,57) ∧ run one 50 zero = some (0,49,1,49,0) ∧
    run one 23 small = some (26,23,0,23,9) ∧
    run one 23 {small with rows := small.rows.reverse} = some (26,23,0,23,9) ∧
    askQty {one with cover := eight} = some 8 ∧
    askQty {one with direct := [Residual.Tests.earlier,first]} = some 20 ∧
    askQty {one with direct := [{first with what := {first.what with units := 40}}]} = some 10 ∧
    askQty {one with direct := [first,first]} = none ∧
    run one 23 {small with verifiedTotal := 10} = none := by
  repeat' first | apply And.intro | rfl

def two := {x with file := {x.file with debt := loan 8 50}, principal := loan 8 50}
def both (n : Nat) := {c with
  words := .series true true,
  catalogue := [x.principal,two.principal], spent := n,
  guaranty := {c.guaranty with scope := .allExistingAndFuture}}
def other (n : Nat) : Input := {here n with
  cover := both n, second := some ⟨two.file,rates⟩,
  book := [(8,oldCash n)], entries := [Single.record two (oldCash n) n]}
def limit (h : Input) (l : Option Nat) :=
  {h with cover := {h.cover with guaranty := {h.cover.guaranty with totalPaymentLimit := l}}}
def mixed : Input := {other 1 with
  cover := both 3,
  book := [(8,oldCash 1),(7,{oldCash 2 with uid := 62,time := ⟨3,4⟩})],
  entries := [Single.record two (oldCash 1) 1,
    Single.record x {oldCash 2 with uid := 62,time := ⟨3,4⟩} 2]}

theorem separateBooks :
    run (limit once none) 50 = some (0,49,1,50,40) ∧
    run (limit once (some 50)) 50 = some (0,49,1,50,40) ∧
    prior (other 1) = ⟨0,1⟩ ∧ askQty (other 1) = some 50 ∧
    run (other 1) 50 = some (0,50,0,50,40) ∧
    run (limit (other 1) (some 50)) 50 = some (1,49,1,49,40) ∧
    run {once with direct := [first]} 50 = some (0,48,2,49,40) ∧
    run {other 1 with direct := [first]} 50 = some (0,49,1,49,40) ∧
    prior mixed = ⟨2,1⟩ ∧ run mixed 50 = some (0,48,2,50,40) ∧
    run (limit mixed (some 50)) 50 = some (1,47,3,49,40) ∧
    run (limit {here 3 with direct := [first]} (some 8)) 50 = some (41,5,45,8,40) ∧
    run (limit {other 3 with direct := [first]} (some 8)) 50 = some (44,5,45,5,40) ∧
    askQty (limit (here 8) (some 8)) = none ∧ askQty (here 50) = none := by
  repeat' first | apply And.intro | rfl
def noProof := {base with notice := {base.notice with proof := ⟨.unknown,.no,.no⟩}}
def beforeDeath := {base with cut := ⟨1,1⟩}
def wrongDead := {base with notice := {base.notice with event := {forty.event with who := 6}}}
def uncertain := {base with notice := {base.notice with proof := ⟨.yes,.unknown,.no⟩}}
def notDue := {base with main := {base.main with source := {x.file with defaultAt := none}}}
def blocked := {forty with shape := {forty.shape with creditor := ⟨true,false⟩}}
def unrelated := {forty with event := {forty.event with estate := 17}}
def stranger := {once with cover := {c with guaranty := {c.guaranty with scope := .specified 8}}}
def extinguished := {base with notice := {base.notice with proof := ⟨.yes,.yes,.no⟩}}
def noTransfer := {base with ordinary := .unknown}

theorem differentQuestions :
    barred base (target base) = true ∧ barred once (target once) = true ∧
    barred noProof (target noProof) = false ∧ barred beforeDeath (target beforeDeath) = false ∧
    barred wrongDead (target wrongDead) = false ∧ barred stranger (target stranger) = false ∧
    barred base {target base with raisedBy := 4} = false ∧
    barred base {target base with against := 4} = false ∧
    barred base {target base with instrument := 7} = false ∧
    barred base {target base with principal := 8} = false ∧
    barred base {target base with estate := 17} = false ∧
    barred notDue (target base) = true ∧ askQty notDue = none ∧
    barred uncertain (target base) = true ∧ askQty uncertain = none ∧
    askQty extinguished = none ∧ barred (limit base (some 0)) (target base) = true ∧
    askQty (limit base (some 0)) = none ∧ askQty (limit base (some 8)) = some 8 ∧
    askQty base = some 50 ∧ askQty noTransfer = some 50 ∧
    (move base unknown.shape last 7 (pay 50)).isSome = true ∧
    run base 50 unknown = none ∧ run base 50 {forty with complete := .unknown} = none ∧
    run base 50 zero = some (0,50,0,50,0) ∧
    run base 50 blocked = none ∧ run base 50 unrelated = none ∧ run noTransfer 50 = none := by
  repeat' first | apply And.intro | rfl

def raw := {once with book := [], entries := []}
def debit := Single.record x (oldCash 1) 1
def fake := {debit with delivery := {debit.delivery with what := {debit.delivery.what with forKey := 8}}}
def pastEvent := {first with uid := 61}
def double := {once with
  cover := {once.cover with spent := 2}, book := [(7,oldCash 1),(7,oldCash 1)], entries := [debit,debit]}
def noSplit := {other 1 with cover := once.cover}
def erroneous := {other 1 with second := some ⟨x.file,rates⟩}
def badUnit := {two.principal with object := .money 2}
def alien := {other 1 with
  second := some ⟨{two.file with debt := badUnit},rates⟩,
  cover := {both 1 with catalogue := [x.principal,badUnit]}}

theorem falsification :
    books raw = false ∧ askQty raw = none ∧ run raw 50 = none ∧
    run {once with cover := c} 50 = none ∧ run {once with cover := {c with spent := 2}} 50 = none ∧
    run {once with entries := []} 50 = none ∧ run {once with book := []} 50 = none ∧
    run double 50 = none ∧ run {once with direct := [pastEvent]} 50 = none ∧
    run {once with entries := [{debit with attributed := 2}]} 50 = none ∧
    run {once with entries := [{debit with basis := 7}]} 50 = none ∧
    run {once with book := [(7,oldCash 2)]} 50 = none ∧
    run {once with book := [(8,oldCash 1)]} 50 = none ∧
    run {other 1 with entries := [debit]} 50 = none ∧
    run {once with entries := [fake],book := [(8,oldCash 1)]} 50 = none ∧
    run noSplit 50 = none ∧ run erroneous 50 = none ∧ run alien 50 = none ∧
    run {other 1 with cover := {both 1 with catalogue := [x.principal]}} 50 = none ∧
    run {other 1 with cover := {both 1 with catalogue := [x.principal,two.principal,two.principal]}} 50 = none ∧
    run {here 1 with cut := atStart} 50 = none ∧
    run {here 1 with start := atEnd} 50 = none ∧
    run (here 51) 50 = none ∧ run (limit (here 9) (some 8)) 50 = none := by
  repeat' first | apply And.intro | rfl

def invalid (e : Item Delivery) := payment once forty last 7 e

theorem keysAndCuts :
    payment once forty last 8 (pay 50) = none ∧
    payment (other 1) forty last 8 (pay 50) = none ∧
    invalid {pay 50 with what := {(pay 50).what with forKey := 7}} = none ∧
    invalid {pay 50 with what := {(pay 50).what with forKey := 101}} = none ∧
    invalid {pay 50 with what := {(pay 50).what with giver := 0}} = none ∧
    invalid {pay 50 with what := {(pay 50).what with recipient := 4}} = none ∧
    invalid {pay 50 with what := {(pay 50).what with object := .money 2}} = none ∧
    invalid {pay 50 with deal := 12} = none ∧ invalid {pay 50 with uid := 61} = none ∧
    invalid {pay 50 with time := once.cut} = none ∧ invalid {pay 50 with time := ⟨3,6⟩} = none ∧
    payment one forty last 7 {pay 50 with uid := first.uid} = none ∧
    run {one with direct := [first,{Residual.Tests.earlier with time := ⟨3,4⟩}]} 50 = none ∧
    run {one with direct := [first,{Residual.Tests.earlier with time := ⟨3,6⟩}]} 50 =
      some (0,49,1,49,40) ∧
    checkedPayment once x forty last 7 (pay 50) = none ∧
    checkedPayment once {x with due := 48} forty last 7 (pay 50) = none ∧
    checkedPayment once {x with due := 49,principal := two.principal} forty last 7 (pay 50) = none ∧
    (checkedPayment once {x with due := 49} forty last 7 (pay 50)).map
      (fun a => (a.2.successor.units,a.1.excessP)) = some (49,1) := by
  repeat' first | apply And.intro | rfl

def transferred (n rest : Nat) : Transfer.Result :=
  ⟨rest,{x.principal with creditor := 2,units := n},rates,last⟩
def new49 := transferred 49 0
def w49 : Routes.Tape.Balance := ⟨⟨0,0⟩,0,1⟩
def new23 := transferred 23 26
def w23 : Routes.Tape.Balance := ⟨⟨26,26⟩,0,0⟩

theorem partialPayment :
    payment once forty last 7 (pay 23) = some (w23,new23) ∧
    split once new23 forty [⟨15,0⟩,⟨1,24⟩] = true ∧
    split once new23 forty [⟨15,0⟩,⟨11,14⟩] = true ∧
    split once new23 forty [⟨15,0⟩,⟨2,24⟩] = false ∧
    split once new23 forty [⟨15,0⟩,⟨0,25⟩] = false ∧
    split once new23 forty [⟨15,0⟩,⟨12,13⟩] = false ∧
    split once new23 forty [⟨15,1⟩,⟨1,23⟩] = false ∧
    division new23 forty [⟨15,0⟩,⟨1,24⟩] = false ∧
    split once new23 small [⟨2,0⟩,⟨4,3⟩] = true ∧
    split once new23 small [⟨2,0⟩,⟨4,4⟩] = false := by
  repeat' first | apply And.intro | rfl

theorem partialRange (loss : Nat) :
    (LossAt once new23 forty 26 loss ↔ 10 ≤ loss ∧ loss ≤ 24) ∧
    (LossAt once new23 forty 16 loss ↔ loss ≤ 24) := by
  have n : acquired once new23 = 24 := rfl
  have v : estate forty = 40 := rfl
  have m : new23.held = 26 := rfl
  simp only [loss_iff,n,v,m]
  omega

def least (h : Input) (f : File) :=
  (account h f last 7 (pay 50)).map History.Account.leastLoss

theorem values :
    payment once zero last 7 (pay 50) = some (w49,new49) ∧
    payment once forty last 7 (pay 50) = some (w49,new49) ∧
    least once zero = some 50 ∧ least once forty = some 10 ∧ least once sixty = some 0 ∧
    least once unknown = none ∧ least base zero = some 50 ∧ least base forty = some 10 ∧
    least once {forty with rows := [Heirs.Tests.spent,Heirs.Tests.row 5 12 25]} = some 16 ∧
    least once {forty with rows := [Heirs.Tests.row 4 11 15,Heirs.Tests.row 5 11 25]} = none ∧
    split once new49 zero [⟨0,0⟩,⟨0,0⟩] = true ∧ split once new49 zero [⟨0,0⟩,⟨0,1⟩] = false ∧
    split once new49 forty [⟨0,15⟩,⟨0,25⟩] = true ∧ split once new49 forty [⟨0,15⟩,⟨0,26⟩] = false ∧
    split once new49 sixty [⟨0,15⟩,⟨0,35⟩] = true ∧ split once new49 sixty [⟨0,15⟩,⟨0,36⟩] = false := by
  repeat' first | apply And.intro | rfl

theorem zeroForty (loss b : Nat) :
    (LossAt once new49 zero 0 loss ↔ loss = 50) ∧
    (LossAt once new49 forty 0 loss ↔ 10 ≤ loss ∧ loss ≤ 50) ∧
    (Possible once new49 zero 0 b ↔ b = 0) ∧
    (Possible once new49 forty 0 b ↔ b ≤ 40) ∧
    (Possible once new49 forty 0 b → (b + 10 = acquired once new49 ↔ b = 40)) := by
  have firstLoss := fullLoss_iff _ _ _ _ _ _ _ loss values.1 rfl
  have nextLoss := fullLoss_iff _ _ _ _ _ _ _ loss values.2.1 rfl
  have d : fromDebtor once = 0 := rfl
  have n : once.main.source.debt.units = 50 := rfl
  have p : acquired once new49 = 50 := rfl
  have u : estate zero = 0 := rfl
  have v : estate forty = 40 := rfl
  simp only [firstLoss,nextLoss,d,n,possible_iff,p,u,v,true_and]
  omega



theorem cannotReadEstate :
    ¬ ∃ g : Option (Routes.Tape.Balance × Transfer.Result) → Option Nat,
      ∀ f, g (payment once f last 7 (pay 50)) = least once f := by
  rintro ⟨g,s⟩
  have a := s zero
  have b := s forty
  rw [values.1,values.2.2.1] at a
  rw [values.2.1,values.2.2.2.1] at b
  have bad := a.symm.trans b
  cases bad

def hereBoth := {once with cover := both 1,second := (other 1).second}
def away := {other 1 with direct := [first]}




theorem assignmentMatters :
    hereBoth.cover = (other 1).cover ∧ hereBoth.direct = (other 1).direct ∧
    cash hereBoth = cash (other 1) ∧
    run hereBoth 50 = some (0,49,1,50,40) ∧ run (other 1) 50 = some (0,50,0,50,40) ∧
    askQty hereBoth = some 49 ∧ askQty (other 1) = some 50 := by
  repeat' first | apply And.intro | rfl




theorem hidden :
    ask hereBoth = ask away ∧ hereBoth.cover = away.cover ∧
    payment hereBoth zero last 7 (pay 50) = some (w49,new49) ∧
    payment away zero last 7 (pay 50) = some (w49,new49) ∧
    payment hereBoth forty last 7 (pay 50) = some (w49,new49) ∧
    payment away forty last 7 (pay 50) = some (w49,new49) ∧
    least hereBoth zero = some 50 ∧ least away zero = some 49 ∧
    least hereBoth forty = some 10 ∧ least away forty = some 9 ∧
    least hereBoth sixty = some 0 ∧ least away sixty = some 0 := by
  repeat' first | apply And.intro | rfl

theorem invisible_iff (f : File) :
    (∀ a b, Possible hereBoth new49 f a b ↔ Possible away new49 f a b) ↔ estate f ≤ 49 := by
  rw [samePlans_iff]
  change min 50 (estate f) = min 49 (estate f) ↔ estate f ≤ 49
  omega

theorem indistinguishable :
    (∀ a b, Possible hereBoth new49 zero a b ↔ Possible away new49 zero a b) ∧
    (∀ a b, Possible hereBoth new49 forty a b ↔ Possible away new49 forty a b) ∧
    Possible hereBoth new49 sixty 0 50 ∧ ¬ Possible away new49 sixty 0 50 := by
  refine ⟨(invisible_iff _).mpr (by decide),(invisible_iff _).mpr (by decide),?_,?_⟩
  · rw [possible_iff]; decide
  rw [possible_iff]; decide

def view (h : Input) (f : Option File) := assess h forty.shape f last 7 (pay 50)

theorem absentInventory :
    view once none = ⟨true,some ⟨1,2,100,7,.money 1,49⟩,some (w49,new49),none⟩ ∧
    view once (some unknown) = view once none ∧
    (view once (some zero)).detail.map History.Account.leastLoss = some 50 ∧
    (view once (some forty)).detail.map History.Account.leastLoss = some 10 ∧
    (view once (some blocked)).detail = none ∧
    view raw none = ⟨true,none,none,none⟩ ∧
    view noTransfer none = ⟨true,some ⟨1,2,100,7,.money 1,50⟩,none,none⟩ ∧
    move once {forty.shape with debtor := ⟨true,false⟩} last 7 (pay 50) = none ∧
    view noProof none = ⟨false,none,none,none⟩ := by
  repeat' first | apply And.intro | rfl



def sequential : Input := {here 3 with
  book := [(7,oldCash 1),(7,{oldCash 2 with uid := 62,time := ⟨3,4⟩})],
  entries := [debit,Single.record x {oldCash 2 with uid := 62,time := ⟨3,4⟩} 2]}
def cappedOld := limit {here 3 with
  book := [(7,oldCash 4)],
  entries := [Single.record x (oldCash 4) 3]} (some 3)

theorem sequence :
    prior sequential = ⟨3,0⟩ ∧ books sequential = true ∧
    run sequential 50 = some (0,47,3,50,40) ∧
    run {sequential with entries := sequential.entries.reverse} 50 = none ∧
    run {sequential with entries := sequential.entries.reverse,book := sequential.book.reverse} 50 = none ∧
    payment sequential forty last 7 {pay 50 with uid := 62} = none ∧
    books cappedOld = true ∧ askQty cappedOld = none ∧
    books {cappedOld with cover := {cappedOld.cover with spent := 4}} = false ∧
    books {cappedOld with entries := [Single.record x (oldCash 4) 4]} = false := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Transfer.Heirs.History.Tests
