import Dogma.EstimateBoth
import Dogma.GuaranteeTwoReceiptsTests

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
namespace Dogma.Guarantee.EstimateBoth.Tests
open Match.Two.Trial (file first second)
open End.Accord (page)



def base : Match.Two.File :=
  let x := {file.x with dispatch:={file.x.dispatch with assignment:=.withoutConsent}}
  {file with x:={x with marks:=[⟨page x,3,.law,true⟩]}}

def move : Match.Link := ⟨1,4,⟨5,1⟩⟩
def plan : Plan := ⟨base,⟨11,2,⟨30,move⟩⟩,⟨5,⟨31,move⟩,none⟩,⟨1,0⟩⟩

theorem payments :
    cash plan=some ⟨200,100,50,0⟩ ∧
    cash {plan with base:={base with initial:=199}}=some ⟨200,100,1,0⟩ ∧
    cash {plan with base:={base with initial:=200}}=some ⟨200,100,0,0⟩ ∧
    cash {plan with base:={base with given:=[]}}=some ⟨100,100,0,0⟩ ∧
    cash {plan with base:={base with pact:={base.pact with price:=93}}}=some ⟨200,100,50,0⟩ ∧
    cash {plan with base:={base with pact:=Cost.Trials.coveredByBank}}=some ⟨200,0,0,100⟩ := by
  repeat' first | apply And.intro | rfl

def sheets (t : Moment) (principal old next : Nat) : Sheets :=
  ⟨⟨2,1,t,principal⟩,71,⟨1,1,t,old⟩,some ⟨4,1,t,next⟩⟩
def before := sheets plan.first 150 100 100
def exampleAt (n : Nat) : Input :=
  ⟨plan,⟨[],[]⟩,before,sheets plan.change 150 100 n⟩
def normal : Principal := ⟨71,false,false,0,0,0,50,52⟩
def quiet : Risk := ⟨false,0,0⟩
def early : View := ⟨normal,quiet,some quiet⟩
def standard (v : View) : Report := ⟨⟨200,100,50,0⟩,0,100,early,v⟩



theorem wealth :
    evaluate (exampleAt 40)=some (standard ⟨normal,quiet,some ⟨false,60,10⟩⟩) ∧
    evaluate (exampleAt 49)=some (standard ⟨normal,quiet,some ⟨false,51,1⟩⟩) ∧
    evaluate (exampleAt 50)=some (standard ⟨normal,quiet,some ⟨false,50,0⟩⟩) ∧
    evaluate (exampleAt 99)=some (standard ⟨normal,quiet,some ⟨false,1,0⟩⟩) ∧
    evaluate (exampleAt 100)=some (standard early) ∧
    evaluate (exampleAt 130)=some (standard early) := by
  repeat' first | apply And.intro | rfl

def previous (b : Person) (seen : Moment) : LaterDemand :=
  let debt := {builder with key:=21,deal:=22,source:=22,creditor:=b}
  let receipt : Item Dogma.Delivery := ⟨41,22,⟨0,4⟩,⟨21,2,b,.money 1,100⟩⟩
  let g := {bank with id:=23,secured:=21,issued:=⟨0,3⟩,parties:={bank.parties with named:=b}}
  let r : Order := ⟨23,21,2,3,⟨0,2⟩,b,b,22⟩
  ⟨⟨debt,receipt,seen⟩,g,r,⟨42,23,⟨0,5⟩,{bill with promise:=23,byWhom:=b}⟩⟩

def informed (a : LaterDemand) : Input :=
  {exampleAt 100 with history:=⟨[],[a]⟩}
def news := previous 4 plan.change
def concern : Risk := ⟨true,0,0⟩



theorem behavior :
    evaluate (informed news)=some (standard ⟨normal,quiet,some concern⟩) ∧
    evaluate (informed (previous 1 plan.change))=some (standard ⟨normal,concern,some quiet⟩) ∧
    evaluate (informed (previous 4 ⟨5,2⟩))=some (standard early) ∧
    evaluate (informed (previous 6 plan.change))=some (standard early) ∧
    evaluate (informed {news with demand:={news.demand with time:=⟨0,4⟩}})=some (standard early) ∧
    evaluate (informed {news with demand:={news.demand with deal:=24}})=some (standard early) ∧
    evaluate (informed {news with demand:={news.demand with
      what:={news.demand.what with byWhom:=1}}})=some (standard early) ∧
    evaluate (informed {news with prior:={news.prior with
      receipt:={news.prior.receipt with what:={news.prior.receipt.what with units:=99}}}})=
        some (standard early) := by
  repeat' first | apply And.intro | rfl

def overdue (who : Person) : DatedBill := ⟨(previous who plan.change).prior,⟨0,3⟩⟩
def trade (who : Person) := {exampleAt 100 with history:=⟨[overdue who],[]⟩}

theorem debtor :
    evaluate (trade 3)=some (standard {early with debtor:={normal with lateHere:=true}}) ∧
    evaluate (trade 6)=some (standard {early with debtor:={normal with lateElsewhere:=true}}) ∧
    evaluate {exampleAt 100 with later:=sheets plan.change 200 100 100}=
      some (standard {early with debtor:={normal with recourseAfter:=0,combinedGap:=2}}) ∧
    evaluate {exampleAt 100 with later:=sheets plan.change 99 100 100}=
      some (standard ⟨⟨71,false,false,1,0,1,100,103⟩,⟨false,0,1⟩,some ⟨false,0,1⟩⟩) ∧
    evaluate {exampleAt 100 with later:={sheets plan.change 150 100 100 with activity:=72}}=
      some (standard {early with debtor:={normal with activity:=72}}) := by
  repeat' first | apply And.intro | rfl

def go (x : Match.Two.File) : Input :=
  {exampleAt 100 with plan:={plan with base:=x}}
def later := sheets plan.change 150 100 100
def unknown : Input :=
  {exampleAt 40 with plan:={plan with identified:=plan.change}}
def hidden := {early with proposed:=none}



theorem timing :
    evaluate unknown=some ⟨⟨200,100,50,0⟩,0,100,hidden,⟨normal,quiet,some ⟨false,60,10⟩⟩⟩ ∧
    evaluate {unknown with early:={before with candidate:=none}}=evaluate unknown ∧
    evaluate {exampleAt 100 with early:={before with candidate:=none}}=none ∧
    evaluate {exampleAt 100 with later:={later with candidate:=none}}=none ∧
    evaluate {exampleAt 100 with later:={later with candidate:=some ⟨1,1,plan.change,100⟩}}=none ∧
    evaluate {exampleAt 100 with later:={later with principal:=⟨2,2,plan.change,150⟩}}=none ∧
    evaluate {exampleAt 100 with early:=later}=none ∧
    evaluate {unknown with plan:={plan with identified:=⟨5,2⟩}}=none := by
  repeat' first | apply And.intro | rfl




def assign (b : Person) (t : Moment) : Plan :=
  ⟨base,⟨11,2,⟨30,⟨1,b,t⟩⟩⟩,⟨5,⟨31,⟨1,b,t⟩⟩,none⟩,⟨1,0⟩⟩

theorem rejection :
    cash {plan with base:=file}=none ∧
    cash {plan with main:={plan.main with change:=⟨30,{move with next:=6}⟩}}=none ∧
    cash {plan with main:={plan.main with debtor:=7}}=none ∧
    cash {plan with side:={plan.side with change:=⟨28,move⟩}}=none ∧
    cash (assign 1 plan.change)=none ∧ cash (assign 2 plan.change)=none ∧
    cash (assign 3 plan.change)=none ∧ cash (assign 4 ⟨2,1⟩)=none ∧
    cash (assign 4 first.time)=none ∧
    cash {plan with base:={base with given:=[{first with time:=second.time}]}}=none ∧
    cash {plan with base:={base with x:={base.x with history:=[post 4 second]}}}=none ∧
    cash {plan with base:={base with documents:=[]}}=none := by
  repeat' first | apply And.intro | rfl

def pair (n m : Nat) : Input :=
  let a := {first with what:={first.what with units:=n}}
  let e := {second with what:={second.what with units:=m}}
  go {base with given:=[a],x:={base.x with history:=[e]}}

def numbers (i : Input) :=
  (evaluate i).map fun r =>
    (r.openDebt,r.excess,r.illustration,r.change.debtor.recourseAfter,r.change.debtor.combinedGap)




theorem separation :
    numbers (pair 60 40)=some (40,0,⟨100,40,0,0⟩,0,0) ∧
    numbers (pair 60 41)=some (40,1,⟨101,41,0,0⟩,0,0) ∧
    numbers (pair 60 100)=some (40,60,⟨160,100,10,0⟩,10,12) ∧
    numbers (go {base with given:=[]})=some (100,0,⟨100,100,0,0⟩,0,0) ∧
    numbers (go {base with pact:={base.pact with price:=93}})=some (0,100,⟨200,100,50,0⟩,50,143) ∧
    numbers (go {base with pact:=Cost.Trials.coveredByBank})=some (0,100,⟨200,0,0,100⟩,0,0) := by
  repeat' first | apply And.intro | rfl



theorem improvement :
    evaluate {exampleAt 100 with later:=sheets plan.change 150 40 100}=
      some (standard ⟨normal,⟨false,60,10⟩,some quiet⟩) ∧
    evaluate {exampleAt 100 with early:=sheets plan.first 150 100 40}=
      some ⟨⟨200,100,50,0⟩,0,100,⟨normal,quiet,some ⟨false,60,10⟩⟩,early⟩ := by
  repeat' first | apply And.intro | rfl

theorem fee :
    let high := go {base with pact:={base.pact with price:=151}}
    (evaluate high).map (fun r =>
      (r.before.debtor.feeGap,r.before.debtor.recourseAfter,r.before.debtor.combinedGap))=
        some (1,50,201) := by
  rfl



theorem counterexample :
    let a := exampleAt 100
    let b := exampleAt 40
    let c := informed news
    a.plan=b.plan ∧ a.plan=c.plan ∧ a.early=b.early ∧ a.early=c.early ∧
      ∃ x y z, Result a x ∧ Result b y ∧ Result c z ∧
        x.illustration=y.illustration ∧ x.illustration=z.illustration ∧
        x.before=y.before ∧ x.before=z.before ∧ x.change.current=y.change.current ∧
        x.change.current=z.change.current ∧ x.change.proposed≠y.change.proposed ∧
        x.change.proposed≠z.change.proposed ∧ y.before.proposed≠y.change.proposed := by
  refine ⟨rfl,rfl,rfl,rfl,standard early,standard ⟨normal,quiet,some ⟨false,60,10⟩⟩,
    standard ⟨normal,quiet,some concern⟩, (evaluate_iff ..).mp wealth.2.2.2.2.1,
    (evaluate_iff ..).mp wealth.1,(evaluate_iff ..).mp behavior.1,?_⟩
  repeat' first | apply And.intro | rfl | decide

end Dogma.Guarantee.EstimateBoth.Tests
