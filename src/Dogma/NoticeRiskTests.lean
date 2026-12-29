import Dogma.NoticeRiskRecovery

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
namespace Dogma.Cession.NoticeRisk.Tests
open Cession.Trials (m)
open Mail.Trials (letter x sentByNew oral)
open Forward (Pay)



def deal (portion : Nat) : Bank.Placement :=
  let a := Bank.Tests.assignment portion
  {a with r := {a.r with terms := ⟨⟨9,1⟩,none,none⟩}}
def whole := deal 100
def part := deal 40
def now : Moment := ⟨9,2⟩
def pay (who n : Nat) : Pay := ⟨18,17,now,⟨7,2,who,.money 1,n⟩⟩
def mail (ls : List Mail.Letter) : Post := ⟨.yes,ls,[]⟩
def empty := mail []
def early := mail [sentByNew]
def late := mail [letter m 6 9 3]
def sent := mail [{sentByNew with reached := none}]
def tie := letter m 6 9 2
def both := mail [sentByNew,x]
def doubtful := {empty with inventory := Evidence.unknown}

def before (f : Post) (t := now) :=
  (inspect whole t f).map fun z => (z.bearer,z.canWithhold,z.onLetter.map (·.byAuthor))

def figures (a : Bank.Placement) (p : Pay) (f : Post) :=
  (book a p f).map fun r => (r.highOld,least r,most r,balance a r,r.unapplied)

def changeBy (a : Bank.Placement) (p : Pay) (f : Post) (who := 6) :=
  difference a p f (add f a.m who ⟨9,1⟩)

theorem noPayment :
    before empty = some (some 6,true,none) ∧
    before early = some (none,true,some .mayAsk) ∧
    before (mail [x]) = some (none,false,some .excluded) ∧
    before both = before (mail [x]) ∧ before (mail [x,sentByNew]) = before both ∧
    before {early with papers := [Bank.Tests.proven]} = some (none,false,some .alreadyShown) ∧
    before {empty with papers := [Bank.Tests.proven]} = some (some 6,false,none) ∧
    before {early with papers := [Mail.Trials.contract]} = before early ∧
    book whole (pay 3 0) empty = none := by
  repeat' first | apply And.intro | rfl

theorem samePayment :
    figures whole (pay 3 100) empty = some (0,100,100,0,0) ∧
    figures whole (pay 3 100) sent = figures whole (pay 3 100) empty ∧
    figures whole (pay 3 100) late = figures whole (pay 3 100) empty ∧
    before late ⟨9,4⟩ = before early ∧
    figures whole (pay 3 100) early = some (0,0,0,100,100) ∧
    figures whole (pay 3 100) (mail [x]) = figures whole (pay 3 100) early ∧
    figures whole (pay 3 100) both = figures whole (pay 3 100) early ∧
    changeBy whole (pay 3 100) sent = some 100 ∧
    changeBy whole (pay 3 100) late 3 = some 100 ∧
    changeBy whole (pay 3 100) empty = some 100 ∧
    changeBy whole (pay 3 100) early = some 0 ∧
    changeBy whole (pay 3 100) (mail [x]) = some 0 ∧
    changeBy whole (pay 3 100) both = some 0 := by
  repeat' first | apply And.intro | rfl

theorem smaller :
    figures whole (pay 3 35) empty = some (0,35,35,65,0) ∧
    figures whole (pay 3 35) early = some (0,0,0,100,35) ∧
    changeBy whole (pay 3 35) late = some 35 ∧
    figures whole (pay 6 35) empty = some (0,35,35,65,0) ∧
    figures whole (pay 6 35) early = figures whole (pay 6 35) empty ∧
    changeBy whole (pay 6 35) empty = some 0 ∧
    figures whole (pay 6 100) empty = some (0,100,100,0,0) ∧
    figures part (pay 3 100) empty = some (60,40,40,0,0) ∧
    figures part (pay 3 100) early = some (60,0,0,40,40) ∧
    figures part (pay 3 75) sent = some (60,15,40,25,0) ∧
    changeBy part (pay 3 75) empty = some 15 ∧
    changeBy part (pay 3 60) empty = some 0 ∧
    changeBy part (pay 3 61) empty = some 1 ∧
    changeBy part (pay 6 40) empty = some 0 := by
  repeat' first | apply And.intro | rfl

theorem dataQuality :
    before sent = before empty ∧ before (mail [oral]) = before empty ∧
    before (mail [{sentByNew with about := {m with key:=8}}]) = before empty ∧
    before (mail [{x with addressed:=5}]) = before empty ∧
    before (mail [{x with fromParty:=7}]) = before empty ∧
    before (mail [{x with names:=7}]) = before empty ∧
    before (mail [{x with specific:=false}]) = before empty ∧
    before (mail [tie]) = none ∧ book whole (pay 3 35) (mail [tie]) = none ∧
    before (mail [tie,sentByNew]) = before early ∧
    before (mail [{x with sent:=now}]) = none ∧
    before doubtful = none ∧ book whole (pay 3 35) doubtful = none ∧
    book whole (pay 3 35) {empty with inventory:=.conflict} = none ∧
    figures whole (pay 6 35) doubtful = some (0,35,35,65,0) ∧
    book whole (pay 7 35) empty = none ∧ book whole (pay 3 101) empty = none ∧
    book part (pay 6 41) empty = none ∧
    book whole {pay 3 35 with uid:=m.id} empty = none ∧
    book whole {pay 3 35 with time:=m.date} empty = none ∧
    book whole {pay 3 35 with deal:=19} empty = none ∧
    inspect (deal 101) now empty = none ∧
    inspect {whole with bargain:={whole.bargain with willGive:=false}} now empty = none := by
  repeat' first | apply And.intro | rfl

def file (obvious blocks : Bool) : Deposit.File :=
  let v : Deposit.Visit :=
    ⟨{Venue.pay with claim:=Forward.dest whole.r m, born:=⟨2,1⟩},now,21,[],[]⟩
  ⟨{visit:=v,issue:=.rivals 3,evident:=obvious,prevents:=if blocks then [.dispute] else []},
    none,⟨40,.notary,false⟩,none⟩

theorem uncertainty :
    deposit whole now (file true true) = some true ∧
    deposit whole now (file false true) = some false ∧
    deposit whole now (file true false) = some false ∧
    deposit part now (file true true) = none ∧
    deposit whole now {file true true with office:=⟨40,.court,false⟩} = some false := by
  repeat' first | apply And.intro | rfl

def wire (n : Nat) : Forward.Remit := ⟨m,18,⟨19,17,⟨10,1⟩,⟨7,3,6,.money 1,n⟩⟩⟩
def later (n : Nat) : Later :=
  ⟨⟨11,1⟩,.yes,if n = 0 then none else some (wire n),.unknown,.no⟩

def follow (f : Post) (u : Later) :=
  (ledger whole (pay 3 35) f u).map fun a =>
    (a.initial.event.what.recipient,a.initial.balance,a.cash,a.alreadyPaid,
      due whole (pay 3 35) f u)

theorem forwarding :
    follow empty (later 0) = some (3,65,0,0,some 35) ∧
    follow empty (later 12) = some (3,65,12,12,some 23) ∧
    follow sent (later 35) = some (3,65,35,35,some 0) ∧
    follow late (later 12) = follow empty (later 12) ∧
    follow empty {later 12 with otherTerms:=.yes} = some (3,65,12,12,none) ∧
    follow empty {later 12 with otherTerms:=.unknown} = some (3,65,12,12,none) ∧
    follow early (later 0) = some (3,100,0,0,none) ∧
    follow early {later 0 with attributed:=.yes} = some (3,100,0,0,some 35) ∧
    follow early {later 0 with attributed:=.no} = some (3,100,0,0,some 0) ∧
    follow early {later 0 with attributed:=.conflict} = some (3,100,0,0,none) ∧
    follow early (later 12) = some (3,100,12,0,none) ∧
    follow early (later 35) = some (3,100,35,0,some 0) := by
  repeat' first | apply And.intro | rfl

theorem otherEvent :
    follow empty (later 36) = none ∧
    follow empty {later 12 with inventory:=.unknown} = none ∧
    follow empty {later 12 with cut:=now} = none ∧
    follow empty {later 12 with remit:=some {wire 12 with source:=29}} = none ∧
    follow empty {later 12 with remit:=some {wire 12 with move:={m with id:=20}}} = none ∧
    follow empty {later 12 with remit:=some {wire 12 with send:=pay 6 12}} = none ∧
    follow empty {later 12 with remit:=some {wire 12 with send:={(wire 12).send with
      what:={ (wire 12).send.what with recipient:=5}}}} = none ∧
    ledger whole (pay 6 35) empty (later 0) = none ∧
    ledger part (pay 3 75) empty (later 12) = none := by
  repeat' first | apply And.intro | rfl

def cost : CostFile :=
  ⟨m,18,41,71,⟨22,55,⟨12,1⟩,⟨73,6,8,.money 1,7⟩⟩,.yes,⟨13,1⟩,.missing,.yes,.yes,72⟩

def further (c : CostFile) :=
  let a := pay 3 35
  let u := later 12
  (outlay whole a u c,repairLoss whole a empty u c,
    (damages whole a empty u c).map (fun b => (b.creditor,b.debtor,b.source,b.key,b.units)))

theorem separate :
    further cost = (some 7,some 7,some (6,3,71,72,7)) ∧
    further {cost with basis:=.no} = (some 7,some 7,none) ∧
    further {cost with basis:=.unknown} = (some 7,some 7,none) ∧
    further {cost with caused:=.no} = (some 7,none,none) ∧
    further {cost with caused:=.unknown} = (some 7,none,none) ∧
    further {cost with breach:=.none} = (some 7,none,none) ∧
    further {cost with damageKey:=71} = (some 7,some 7,none) ∧
    further {cost with verified:=.unknown} = (none,none,none) ∧
    further {cost with origin:=17} = (none,none,none) ∧
    further {cost with transfer:={m with next:=5}} = (none,none,none) ∧
    further {cost with expense:={cost.expense with time:=now}} = (none,none,none) ∧
    damages whole (pay 3 35) empty (later 35) cost = none := by
  repeat' first | apply And.intro | rfl



theorem independentCost :
    let u := {later 12 with attributed:=Evidence.yes}
    let p := pay 3 35
    changeBy whole p empty = some 35 ∧ changeBy whole p early = some 0 ∧
    due whole p empty u = some 23 ∧ due whole p early u = some 23 ∧
    repairLoss whole p empty u cost = some 7 ∧ repairLoss whole p early u cost = some 7 ∧
    damages whole p empty u cost = damages whole p early u cost := by
  repeat' first | apply And.intro | rfl




theorem counterexamples :
    (¬ ∀ f : Post, before f = some (some 6,true,none) →
      changeBy whole (pay 6 35) f = some 35) ∧
    (¬ ∀ f : Post, changeBy whole (pay 3 35) f = some 35 →
      due whole (pay 3 35) f (later 35) = some 35) ∧
    (¬ ∀ f : Post, before f = some (none,true,some .mayAsk) →
      changeBy whole (pay 3 35) f = some 35) ∧
    (¬ ∀ c, repairLoss whole (pay 3 35) empty (later 12) c = some 7 →
      ∃ b, damages whole (pay 3 35) empty (later 12) c = some b) ∧
    (∃ f g : Post, f.letters = doubtful.letters ∧ g.letters = sentByNew :: doubtful.letters ∧
      f.inventory = .yes ∧ g.inventory = .yes ∧ f.papers = g.papers ∧
      changeBy whole (pay 3 35) f = some 35 ∧ changeBy whole (pay 3 35) g = some 0) := by
  refine ⟨?_,?_,?_,?_,⟨empty,early,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · intro h
    have e : some (0 : Nat) = some 35 := h empty rfl
    contradiction
  · intro h
    have e : some (0 : Nat) = some 35 := h sent rfl
    contradiction
  · intro h
    have e : some (0 : Nat) = some 35 := h early rfl
    contradiction
  · intro h
    obtain ⟨b,e⟩ := h {cost with basis:=.no} rfl
    change none = some b at e
    contradiction

end Dogma.Cession.NoticeRisk.Tests
