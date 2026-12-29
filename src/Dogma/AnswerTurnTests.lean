import Dogma.AnswerTurnResult
import Dogma.ReplyAmountTests
import Dogma.MeansSeveralTests

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
namespace Dogma.Secondary.AnswerTurn.Tests
open Means Means.Instant Means.Instant.Several Offset
open Dogma.Secondary.Trials (call last cut reply)
open Means.Instant.Test (item bank noOther facts paid paper served)
open Means.Instant.Several.Tests (savings)
open Correspondence.Tests (note)




def observe (a : Story) (t : Moment) (xs : List Answer) (u w : Nat) (z := 1) : Cut :=
  let b := bank u t
  let c := savings w t
  let d := {Presentation.send z with time:=t}
  let x : Docket :=
    {facts:=a.facts, relation:=a.relation, bank:=b,
     history:=⟨a.request,xs.head?⟩,papers:=a.papers,entries:=a.entries}
  let f := Several.Tests.file x [.bank c]
    [Several.Tests.separate "current" (.bank b),Several.Tests.separate "savings" (.bank c),
      Several.Tests.separate "cross" (.net a.facts)] d
  ⟨d,b,f.extra,f.inventory,some ⟨a.request,t,xs⟩⟩

def exchange (n m : Nat) : Story :=
  {facts:=noOther,relation:=(item 0 noOther).relation,request:=call,
   mail:=[reply n (some last),note m]}

def early : Moment := ⟨6,1⟩
def before : Moment := ⟨3,5⟩
def turn := exchange 0 100
def objection := exchange 80 0
def mid (a : Story) (u w : Nat) (z := 1) :=
  observe a early (a.mail.take 1) u w z
def finalCut (a : Story) (u w : Nat) (z := 1) :=
  observe a cut a.mail u w z



def showFields (p : Effect) (a : Story) (b : Cut) :=
  (evaluate p .uncovered a b).map fun r =>
    [r.gate,r.cash,r.net,r.left,r.available,r.unpaidPart.lo,r.unpaidPart.hi,
     r.limits.block.lo,r.limits.block.hi]

def yesNo (p : Effect) (a : Story) (b : Cut) := AnswerTurn.ask p .uncovered a b
def three (p : Effect) (a : Story) (b : Cut) :=
  (yesNo p a b,AnswerTurn.ask p .exhaust a b,AnswerTurn.ask p .complete a b)



theorem switch :
    (file turn (mid turn 36 63)).docket.history =
      (file turn (finalCut turn 36 63)).docket.history ∧
    Several.Tests.figures (file turn (finalCut turn 36 63))=some [0,0,0,100,99,0,0] ∧
    Correspondence.preliminary .primary .receipt (series turn (mid turn 36 63))=some 0 ∧
    Correspondence.preliminary .primary .receipt (series turn (finalCut turn 36 63))=some 100 ∧
    showFields .keep turn (observe turn before [] 36 63)=some [0,0,0,100,99,0,0,0,0] ∧
    showFields .keep turn (mid turn 36 63)=some [0,0,0,100,99,0,0,0,0] ∧
    showFields .keep turn (finalCut turn 36 63)=some [100,0,0,100,99,100,100,1,1] ∧
    showFields .replace turn (mid turn 36 63)=some [0,0,0,100,99,0,0,0,0] ∧
    showFields .replace turn (finalCut turn 36 63)=some [100,0,0,100,99,100,100,1,1] ∧
    yesNo .keep turn (mid turn 36 63)=some .no ∧
    yesNo .keep turn (finalCut turn 36 63)=some .yes ∧
    yesNo .keep turn (finalCut turn 36 63 2)=some .no ∧
    yesNo .keep turn (finalCut turn 36 64)=some .no ∧
    yesNo .keep turn (finalCut turn 0 0 100)=some .yes ∧
    yesNo .keep turn (finalCut turn 0 0 101)=some .no := by
  repeat' first | apply And.intro | rfl


theorem witnesses :
    FactsAt .keep turn (mid turn 36 63) 0 {} ∧
    FactsAt .keep turn (finalCut turn 36 63) 100 {} ∧
    FactsAt .replace turn (finalCut turn 36 63) 100 {} ∧
    Plan (file turn (finalCut turn 36 63)) {} 99 ∧
    ¬Plan (file turn (finalCut turn 36 63)) {} 100 := by
  have old (b : Cut) (good : check (file turn b)=true)
      (hears : hear (file turn b).docket (file turn b).time=some 0)
      (ledger : (file turn b).ledger=some {}) (bud : budgets (file turn b) {}=true) :
      Basis (file turn b) 0 {} := by
    have u := (check_iff ..).mp good
    exact ⟨u,(hear_iff ..).mp hears,(ledger_iff _ u _).mp ledger,(budgets_iff ..).mp bud⟩
  refine ⟨(projections_iff ..).mpr ⟨rfl,rfl,0,old _ rfl rfl rfl rfl⟩,
    (projections_iff ..).mpr ⟨rfl,rfl,0,old _ rfl rfl rfl rfl⟩,
    (projections_iff ..).mpr ⟨rfl,rfl,0,old _ rfl rfl rfl rfl⟩,
    (plan_iff ..).mpr (Nat.le_refl _),?_⟩
  rw [plan_iff]
  change ¬100 ≤ 99
  decide

theorem contested :
    showFields .replace objection (observe objection before [] 36 43)=
      some [0,0,0,100,79,0,0,0,0] ∧
    showFields .replace objection (mid objection 36 43)=some [80,0,0,100,79,80,80,1,1] ∧
    showFields .keep objection (mid objection 36 44)=some [80,0,0,100,80,80,80,0,0] ∧
    showFields .keep objection (finalCut objection 36 43)=some [80,0,0,100,79,80,80,1,1] ∧
    showFields .replace objection (finalCut objection 36 43)=some [0,0,0,100,79,0,0,0,0] ∧
    three .keep objection (finalCut objection 36 43)=(some .yes,some .no,some .yes) ∧
    three .replace objection (finalCut objection 36 43)=(some .no,some .no,some .no) ∧
    three .keep objection (finalCut objection 36 44)=(some .no,some .no,some .no) ∧
    yesNo .keep objection (mid objection 0 0 79)=some .yes ∧
    yesNo .keep objection (mid objection 0 0 80)=some .yes ∧
    yesNo .keep objection (mid objection 0 0 81)=some .no ∧
    yesNo .replace (exchange 80 79) (finalCut (exchange 80 79) 0 0 79)=some .yes ∧
    yesNo .replace (exchange 80 79) (finalCut (exchange 80 79) 0 0 80)=some .no ∧
    yesNo .keep (exchange 80 79) (finalCut (exchange 80 79) 0 0 80)=some .yes ∧
    yesNo .keep (exchange 80 79) (finalCut (exchange 80 79) 0 0 81)=some .no := by
  repeat' first | apply And.intro | rfl

def late := {turn with mail:=[reply 0 (some ⟨6,0⟩),note 0]}
def quiet := {turn with mail:=[]}
def delayed (u : Moment) := {objection with mail:=[reply 80 (some last),note 0 6 u]}
def inTransit := observe objection cut [reply 80 (some last),
  {note 0 with what:={(note 0).what with received:=none}}] 36 43

theorem time :
    yesNo .keep quiet (observe quiet last [] 0 0)=some .no ∧
    yesNo .keep quiet (mid quiet 0 0 100)=some .yes ∧
    yesNo .keep turn (mid turn 0 0)=some .no ∧
    yesNo .keep late (mid late 0 0 100)=some .yes ∧
    yesNo .replace late (finalCut late 0 0 100)=some .yes ∧
    yesNo .replace (delayed ⟨6,6⟩) inTransit=some .yes ∧
    yesNo .replace (delayed ⟨9,1⟩) inTransit=some .yes ∧
    yesNo .replace objection (observe objection ⟨6,3⟩ objection.mail 36 43)=none ∧
    yesNo .keep turn (observe turn last [reply 0 (some last)] 0 0)=none ∧
    yesNo .keep quiet {mid quiet 0 0 with witness:=none}=none := by
  repeat' first | apply And.intro | rfl

def transfer := paid false 20 71 ⟨6,4⟩
def paidTurn := {turn with entries:=[transfer]}
def paidObjection := {objection with entries:=[transfer]}
def withOffset := {turn with facts:=facts,papers:=fun i => if i=31 then some paper else none}
def posted := {withOffset with entries:=[served]}
def twice := {posted with entries:=[served,{served with uid:=16,time:=⟨3,4⟩}]}

def shared (a : Story) (cap : Nat) : Cut :=
  let b := finalCut a 36 44
  let g : Pool := ⟨"shared",cap,[⟨"A",.bank b.bank⟩,⟨"B",.bank (savings 44 cut)⟩]⟩
  {b with inventory:={b.inventory with pools:=[g,Several.Tests.separate "N" (.net a.facts)]}}



theorem money :
    showFields .keep paidTurn (mid paidTurn 36 43)=some [0,0,0,100,79,0,0,0,0] ∧
    showFields .keep turn (finalCut turn 36 43)=some [100,0,0,100,79,100,100,21,21] ∧
    showFields .keep paidTurn (finalCut paidTurn 36 43)=some [100,20,0,80,79,80,80,1,1] ∧
    showFields .keep paidTurn (finalCut paidTurn 36 44)=some [100,20,0,80,80,80,80,0,0] ∧
    three .keep paidTurn (finalCut paidTurn 36 43)=(some .yes,some .no,some .yes) ∧
    three .keep paidTurn (finalCut paidTurn 36 44)=(some .no,some .no,some .no) ∧
    yesNo .keep paidTurn (finalCut paidTurn 36 43 2)=some .no ∧
    yesNo .keep paidTurn (shared paidTurn 79)=some .yes ∧
    yesNo .keep paidTurn (shared paidTurn 80)=some .no ∧
    yesNo .keep paidTurn (shared paidTurn 43)=none ∧
    showFields .keep paidObjection (finalCut paidObjection 36 43)=
      some [80,20,0,80,79,60,80,0,1] ∧
    yesNo .keep paidObjection (finalCut paidObjection 36 43)=some .unknown ∧
    showFields .replace paidObjection (finalCut paidObjection 36 43)=
      some [0,20,0,80,79,0,0,0,0] := by
  repeat' first | apply And.intro | rfl

theorem possibleAndActual :
    showFields .keep turn (finalCut turn 0 0)=some [100,0,0,100,0,100,100,100,100] ∧
    showFields .keep withOffset (finalCut withOffset 0 0)=some [100,0,0,100,100,100,100,0,0] ∧
    showFields .keep posted (finalCut posted 0 0)=some [100,0,30,70,70,70,70,0,0] ∧
    three .keep withOffset (finalCut withOffset 0 0)=(some .no,some .no,some .no) ∧
    check (file twice (finalCut twice 0 0))=true ∧
    disciplined twice (finalCut twice 0 0)=false ∧
    yesNo .keep twice (finalCut twice 0 0)=none := by
  repeat' first | apply And.intro | rfl

def forged := {turn with mail:=[reply 0 (some last),note 79]}
def recipient := {turn with mail:=[reply 0 (some last),
  {note 100 with what:={(note 100).what with recipient:=3}}]}
def wrongCall := {turn with mail:=[reply 0 (some last),
  {note 100 with what:={(note 100).what with toId:=4}}]}
def sameTime := {turn with mail:=[reply 0 (some last),note 100 6 last ⟨5,1⟩]}
def collision := {paidTurn with mail:=[reply 0 (some last),note 100 71]}
def noTitle := {turn with facts:={noOther with otherRight:=.unknown}}
def tampered := {turn with request:={call with what:={call.what with amount:=99}}}
def altered := {turn with mail:=[reply 0 (some last),note 101 5 ⟨6,4⟩ ⟨6,2⟩]}
def base := finalCut turn 36 63
def gap := {base with inventory:={base.inventory with compatible:=.unknown}}
def stale := {base with bank:=bank 36 early}
def misdirected := {base with demand:={base.demand with what:={base.demand.what with against:=2}}}



theorem attacks :
    check (file forged base)=true ∧
    yesNo .keep forged base=none ∧
    yesNo .keep forged (finalCut forged 36 63)=some .no ∧
    yesNo .keep turn {base with witness:=none}=none ∧
    yesNo .keep turn {base with witness:=(mid turn 36 63).witness}=none ∧
    yesNo .keep turn {base with extra:=[]}=none ∧
    yesNo .keep turn gap=none ∧ yesNo .keep turn stale=none ∧
    yesNo .keep turn misdirected=none ∧ yesNo .keep tampered base=none ∧
    yesNo .keep paidTurn base=none ∧
    yesNo .keep noTitle (finalCut noTitle 36 63)=none ∧
    yesNo .keep recipient (finalCut recipient 36 63)=none ∧
    yesNo .replace wrongCall (finalCut wrongCall 36 63)=none ∧
    yesNo .keep collision (finalCut collision 36 63)=none ∧
    yesNo .replace sameTime (finalCut sameTime 36 63)=none ∧
    yesNo .keep altered (mid turn 36 63)=some .no ∧
    yesNo .keep altered (finalCut altered 36 63)=none ∧
    yesNo .keep turn (observe turn ⟨2,0⟩ [] 0 0)=none := by
  repeat' first | apply And.intro | rfl



theorem refutation :
    ¬ (∀ (a : Story) (b : Cut), (∃ n s, FactsAt .keep a b n s) →
      yesNo .keep a b=Several.examine .uncovered (file a b)) := by
  intro all
  have impossible : some Evidence.yes=some Evidence.no :=
    all turn base ⟨100,{},witnesses.2.1⟩
  cases impossible



theorem bothProjections :
    Correspondence.question .primary {} .receipt (series turn (mid turn 36 63 64))=some .no ∧
    Correspondence.question .primary {} .receipt (series turn (finalCut turn 36 63 64))=some .yes ∧
    yesNo .keep turn (finalCut turn 36 63 64)=some .no ∧
    showFields .keep (exchange 0 80) (finalCut (exchange 0 80) 36 43)=
      some [80,0,0,100,79,80,80,1,1] ∧
    showFields .keep (exchange 0 80) (finalCut (exchange 0 80) 36 44)=
      some [80,0,0,100,80,80,80,0,0] ∧
    ¬∃ s, Basis (file turn base) 100 s := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  rintro ⟨_,k⟩
  have impossible : some (0:Nat)=some 100 := (hear_iff ..).mpr k.heard
  cases impossible



theorem notUnique :
    ¬ (∀ a b r, evaluate .keep .uncovered a b=some r →
      ∀ x y, r.limits.allows x=true → r.limits.allows y=true → x=y) := by
  intro all
  let r : Outcome := ⟨20,0,80,80,⟨60,80⟩,79,⟨false,⟨0,1⟩⟩⟩
  have bad : 0=1 := all paidObjection (finalCut paidObjection 36 43) r rfl 0 1 rfl rfl
  cases bad

end Dogma.Secondary.AnswerTurn.Tests
