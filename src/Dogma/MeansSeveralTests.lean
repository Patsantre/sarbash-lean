import Dogma.MeansSeveral
import Dogma.SecondaryTriedTests
set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace Dogma.Secondary.Means.Instant.Several.Tests
open Offset Dogma.Secondary.Trials Instant.Test





def entry (a : Docket) (e : Register.Event) : Filing :=
  match e.what with
  | .payment _ => ⟨"transfer",e,none⟩
  | .delivery k _ => ⟨"declaration",e,a.papers k⟩

def file (a : Docket) (extra : List Way) (pools : List Pool)
    (d : Presentation.Demand := Presentation.send 1) : File :=
  {docket:=a,demand:=d,extra:=extra,
   inventory:=
    {relation:=a.relation,principal:=a.facts.principal,born:=a.facts.birth,
     history:=visibleHistory a.history d.time,demand:=d,
     filings:=(Register.through a.entries d.time).map (entry a),pools:=pools,
     exhaustive:=.yes,identified:=.yes,compatible:=.yes}}

def separate (name : String) (w : Way) : Pool := ⟨name,100,[⟨name,w⟩]⟩
def pair (a : Docket) (z := 1) :=
  file a [] [separate "loan" (.net a.facts),separate "current" (.bank a.bank)]
    (Presentation.send z)

def first : Facts := {facts with opposite:=Means.Trials.passive 43}
def next (n : Nat) : Facts :=
  let p := Means.Trials.passive n
  {facts with opposite:={p with b:={p.b with key:=9,deal:=19,source:=4}}}
def second := next 57

def debts (d : Facts := second) (a := item 0 first) (z := 1) :=
  file a [.net d]
    [separate "loan" (.net a.facts), separate "sale" (.net d),
     separate "current" (.bank a.bank)] (Presentation.send z)

def savings (n : Nat) (t := cut) (p := Evidence.yes) : Bank :=
  let b := bank n t
  ⟨{b.order with account:=67,permit:=p},{b.funds with account:=67}⟩

def accounts (b : Bank := savings 64) (a := item 36 noOther) (z := 1) :=
  file a [.bank b] [separate "current" (.bank a.bank),separate "savings" (.bank b),
    separate "absent" (.net a.facts)] (Presentation.send z)

def mixed (z := 1) := pair (item 57 first) z

def figures (f : File) :=
  (run .uncovered f).map fun r => [r.gate,r.cash,r.net,r.left,r.available,
    r.limits.block.lo,r.limits.block.hi]

def verdicts (f : File) :=
  (examine .uncovered f,examine .exhaust f,examine .complete f)

def deniedAll := (some Evidence.no,some Evidence.no,some Evidence.no)

theorem simultaneous :
    figures debts=some [100,0,0,100,100,0,0] ∧
    figures accounts=some [100,0,0,100,100,0,0] ∧
    figures mixed=some [100,0,0,100,100,0,0] ∧
    verdicts debts=deniedAll ∧ verdicts accounts=deniedAll ∧ verdicts mixed=deniedAll := by
  repeat' first | apply And.intro | rfl

theorem basisOf (f : File) (a : check f=true) (b : hear f.docket f.time=some 100)
    (c : f.ledger=some {}) (q : budgets f {}=true) : Basis f 100 {} := by
  have v := (check_iff ..).mp a
  exact ⟨v,(hear_iff ..).mp b,(ledger_iff _ v _).mp c,(budgets_iff ..).mp q⟩


theorem examples :
    Basis debts 100 {} ∧ Basis accounts 100 {} ∧ Basis mixed 100 {} ∧
    Plan debts {} 100 ∧ Plan accounts {} 100 ∧ Plan mixed {} 100 ∧
    ¬Plan debts {} 101 := by
  refine ⟨basisOf _ rfl rfl rfl rfl,basisOf _ rfl rfl rfl rfl,basisOf _ rfl rfl rfl rfl,
    (plan_iff ..).mpr (Nat.le_refl _),(plan_iff ..).mpr (Nat.le_refl _),
    (plan_iff ..).mpr (Nat.le_refl _),?_⟩
  rw [plan_iff]
  change ¬101 ≤ 100
  decide



theorem shares :
    Split (Draw debts {}) debts.inventory.pools 100 ∧
    Split (Draw accounts {}) accounts.inventory.pools 100 ∧
    Split (Draw mixed {}) mixed.inventory.pools 100 := by
  constructor
  · exact .cons (x:=43) (y:=57) ((draw_iff ..).mpr (Nat.le_refl _))
      (.cons (x:=57) (y:=0) ((draw_iff ..).mpr (Nat.le_refl _))
        (.cons (x:=0) (y:=0) ((draw_iff ..).mpr (Nat.zero_le _)) .nil))
  constructor
  · exact .cons (x:=36) (y:=64) ((draw_iff ..).mpr (Nat.le_refl _))
      (.cons (x:=64) (y:=0) ((draw_iff ..).mpr (Nat.le_refl _))
        (.cons (x:=0) (y:=0) ((draw_iff ..).mpr (Nat.zero_le _)) .nil))
  · exact .cons (x:=43) (y:=57) ((draw_iff ..).mpr (Nat.le_refl _))
      (.cons (x:=57) (y:=0) ((draw_iff ..).mpr (Nat.le_refl _)) .nil)



def linked (budget : Nat) (z := 1) :=
  file (item 57 first) []
    [⟨"shared",budget,[⟨"loan",.net first⟩,⟨"current",.bank (bank 57)⟩]⟩]
    (Presentation.send z)

theorem overlap :
    figures (linked 80)=some [100,0,0,100,80,20,20] ∧
    verdicts (linked 80 20)=(some .yes,some .no,some .yes) ∧
    verdicts (linked 80 21)=(some .no,some .no,some .yes) ∧
    verdicts (linked 80 100)=(some .no,some .no,some .yes) ∧
    figures (linked 57)=some [100,0,0,100,57,43,43] ∧
    figures (linked 100)=figures mixed ∧
    figures (linked 56)=none ∧
    Presentation.examine {} mixed.docket mixed.demand=some .unknown ∧
    examine .uncovered mixed=some .no ∧ examine .uncovered (linked 80)=some .yes := by
  repeat' first | apply And.intro | rfl



theorem refutation :
    ¬ (∀ f : File, Basis f 100 {} → f.extra=[] →
      Usable f {} (.net f.docket.facts) 43 → Usable f {} (.bank f.docket.bank) 57 →
      Plan f {} 100) := by
  intro all
  have enough := all (linked 80) (basisOf _ rfl rfl rfl rfl) rfl
    ((usable_iff ..).mpr (Nat.le_refl _)) ((usable_iff ..).mpr (Nat.le_refl _))
  have bad : 100 ≤ 80 := (plan_iff ..).mp enough
  omega

theorem short :
    figures (debts (next 56))=some [100,0,0,100,99,1,1] ∧
    verdicts (debts (next 56))=(some .yes,some .no,some .yes) ∧
    verdicts (debts (next 56) (item 0 first) 2)=(some .no,some .no,some .yes) ∧
    figures (pair (item 40 noOther))=some [100,0,0,100,40,60,60] ∧
    verdicts (pair (item 40 noOther) 60)=(some .yes,some .no,some .yes) ∧
    verdicts (pair (item 40 noOther) 61)=(some .no,some .no,some .yes) ∧
    verdicts (pair (item 40 noOther) 100)=(some .no,some .no,some .yes) ∧
    verdicts (pair (item 40 noOther) 101)=deniedAll ∧
    figures (debts (next 80))=some [100,0,0,100,100,0,0] := by
  repeat' first | apply And.intro | rfl

def matures (t : Moment) : Facts := {second with opposite:={second.opposite with term:=.on t}}

theorem asOf :
    figures (debts (matures cut))=figures debts ∧
    figures (debts (matures ⟨6,6⟩))=some [100,0,0,100,43,57,57] ∧
    figures (debts {matures ⟨6,6⟩ with canPrepay:=true})=figures debts ∧
    figures (debts {second with otherBirth:=⟨6,6⟩})=some [100,0,0,100,43,57,57] ∧
    figures (debts {second with barred:=true})=some [100,0,0,100,43,57,57] ∧
    figures (debts {second with opposite:={second.opposite with bars:=[.alimony]}})=
      some [100,0,0,100,43,57,57] ∧
    figures (debts {second with ban:={second.ban with contract:=.yes,scope:={above:=20}}})=
      some [100,0,0,100,63,37,37] ∧
    figures (accounts (savings 64 cut .no))=some [100,0,0,100,36,64,64] ∧
    figures (accounts (savings 64 ⟨6,4⟩))=none ∧
    figures (accounts (savings 64 ⟨6,6⟩))=none := by
  repeat' first | apply And.intro | rfl

def replacePools (f : File) (ps : List Pool) : File :=
  {f with inventory:={f.inventory with pools:=ps}}



def sharedDebts (a : Docket) := replacePools (debts second a)
  [⟨"joint",80,[⟨"loan",.net first⟩,⟨"sale",.net second⟩]⟩,
   separate "current" (.bank a.bank)]

def sharedAccounts := replacePools accounts
  [⟨"joint",64,[⟨"current",.bank (bank 36)⟩,⟨"savings",.bank (savings 64)⟩]⟩,
   separate "absent" (.net noOther)]

def tenPaid := {item 0 first with entries:=[paid false 10 14 ⟨6,4⟩]}

theorem sharedHistory :
    figures (sharedDebts (item 0 first))=some [100,0,0,100,80,20,20] ∧
    figures (sharedDebts tenPaid)=some [100,10,0,90,80,10,10] ∧
    figures (debts second tenPaid)=some [100,10,0,90,90,0,0] ∧
    figures sharedAccounts=some [100,0,0,100,64,36,36] ∧
    examine .uncovered (sharedDebts tenPaid)=some .yes ∧
    examine .uncovered (debts second tenPaid)=some .no := by
  repeat' first | apply And.intro | rfl

def aliasDebt : Facts :=
  {first with opposite:={first.opposite with b:={first.opposite.b with key:=9,units:=57}}}

def aliasAccount := replacePools accounts
  [⟨"a",100,[⟨"same account",.bank (bank 36)⟩]⟩,
   ⟨"b",100,[⟨"same account",.bank (savings 64)⟩]⟩,separate "absent" (.net noOther)]

def twice := replacePools mixed
  [⟨"shared",80,[⟨"loan",.net first⟩]⟩,⟨"shared",80,[⟨"current",.bank (bank 57)⟩]⟩]

theorem duplicates :
    figures (debts first)=none ∧ figures (debts aliasDebt)=none ∧
    figures (accounts (bank 36))=none ∧ figures aliasAccount=none ∧ figures twice=none ∧
    figures {mixed with extra:=[.net first]}=none ∧
    figures (replacePools mixed (mixed.inventory.pools ++ [separate "copy" (.net first)]))=none ∧
    figures (replacePools debts (pair debts.docket).inventory.pools)=none ∧
    figures {debts with extra:=[]}=none ∧
    figures (replacePools debts debts.inventory.pools.reverse)=figures debts := by
  repeat' first | apply And.intro | rfl

def otherPrincipal := {first.principal with b:={first.principal.b with source:=42}}
def wrongParty := {second.opposite.b with debtor:=3}
def alteredCash := {savings 64 with order:={(savings 64).order with deal:=18}}

theorem identities :
    figures (debts {second with principal:=otherPrincipal})=none ∧
    figures (debts {second with birth:=⟨1,1⟩})=none ∧
    figures (debts {second with opposite:={second.opposite with b:=wrongParty}})=none ∧
    figures {debts with extra:=[.net (next 58)]}=none ∧
    figures {debts with inventory:={debts.inventory with principal:=otherPrincipal}}=none ∧
    figures {debts with demand:=Presentation.send 2}=none ∧
    figures {debts with inventory:={debts.inventory with history:=(item 0 first 99).history}}=none ∧
    figures (accounts alteredCash)=none ∧
    figures (file mixed.docket [] mixed.inventory.pools
      {mixed.demand with what:={mixed.demand.what with against:=2}})=none ∧
    figures (file mixed.docket [] mixed.inventory.pools
      {mixed.demand with what:={mixed.demand.what with principalCall:=6}})=none := by
  repeat' first | apply And.intro | rfl

theorem gaps :
    examine .uncovered {mixed with inventory:={mixed.inventory with exhaustive:=.unknown}}=none ∧
    examine .uncovered {mixed with inventory:={mixed.inventory with identified:=.unknown}}=none ∧
    examine .uncovered {mixed with inventory:={mixed.inventory with compatible:=.unknown}}=none ∧
    figures (debts {second with otherRight:=.unknown})=none ∧
    figures (debts {second with otherRight:=.no})=some [100,0,0,100,43,57,57] ∧
    figures (debts {second with ban:={second.ban with law:=.unknown}})=none ∧
    figures (accounts (savings 64 cut .unknown))=none ∧
    figures (accounts (savings 64 cut .conflict))=none ∧
    figures (pair (item 0 {noOther with right:=.unknown}))=none ∧
    figures (pair (item 0 noOther))=some [100,0,0,100,0,100,100] := by
  repeat' first | apply And.intro | rfl



def waitFor (t : Moment) := accounts (savings 0) {noAnswer t with bank:=bank 36}

theorem gates :
    figures (accounts (savings 0) (item 36 noOther 0))=some [0,0,0,100,36,0,0] ∧
    figures (accounts (savings 0) (item 36 noOther 80))=some [80,0,0,100,36,44,44] ∧
    figures (waitFor cut)=some [0,0,0,100,36,0,0] ∧
    figures (waitFor ⟨6,4⟩)=some [100,0,0,100,36,64,64] ∧
    figures (accounts (savings 0) {item 36 noOther with relation:={basic 100 with bound:=28}})=
      some [100,0,0,100,36,28,28] ∧
    figures (accounts (savings 64) (item 36 noOther 80))=some [80,0,0,100,100,0,0] := by
  repeat' first | apply And.intro | rfl



def letter : Item Statement := ⟨32,19,⟨6,0⟩,⟨1,2,7,9,30,none⟩⟩
def receipt : Register.Event := ⟨15,19,⟨6,1⟩,.delivery 32 2⟩
def received (es : List Register.Event) := debts second
  {item 0 first with papers:=fun k => if k=32 then some letter else none, entries:=es}

def balances (f : File) := f.ledger.map fun s =>
  [Register.room s f.main,Register.room s first.opposite,Register.room s second.opposite]

theorem actualBook :
    figures (received [])=some [100,0,0,100,100,0,0] ∧
    figures (received [{receipt with what:=.delivery 32 1}])=figures (received []) ∧
    figures (received [{receipt with time:=⟨6,6⟩}])=figures (received []) ∧
    figures (received [receipt])=some [100,0,30,70,70,0,0] ∧
    balances (received [receipt])=some [70,43,27] ∧
    balances (received [receipt,{receipt with uid:=16,time:=⟨6,2⟩}])=some [70,43,27] ∧
    figures (received [receipt,paid false 13 17 ⟨6,4⟩])=some [100,13,30,57,57,0,0] ∧
    figures (received [receipt,receipt])=none ∧
    figures (received [receipt,paid false 71 17 ⟨6,4⟩])=none ∧
    figures (debts second (real first))=some [100,0,30,70,70,0,0] ∧
    balances (debts second (real first))=some [70,13,57] := by
  repeat' first | apply And.intro | rfl

def partialPayment (z : Nat) := pair {moved 30 with history:=(item 0 noOther 60).history} z

theorem payment :
    figures (pair (moved 60))=some [100,60,0,40,0,40,40] ∧
    figures (pair (moved 100))=some [100,100,0,0,0,0,0] ∧
    figures (pair (item 100 noOther))=some [100,0,0,100,100,0,0] ∧
    figures (partialPayment 31)=some [60,30,0,70,0,30,60] ∧
    examine .uncovered (partialPayment 30)=some .yes ∧
    examine .uncovered (partialPayment 31)=some .unknown ∧
    examine .uncovered (partialPayment 61)=some .no := by
  repeat' first | apply And.intro | rfl



def tried (f : File) (i := Presentation.Tried.Tests.witness) :=
  (Presentation.Tried.explain {} f.docket f.demand i f.choice).map fun x =>
    (x.first.canDebit,x.second.canDebit,x.aggregate)

def afterEmpty (now other : Nat) :=
  accounts (savings other) (item now noOther) 100

theorem emptyBank :
    tried (afterEmpty 0 0)=some (0,0,.yes) ∧
    examine .uncovered (afterEmpty 0 0)=some .yes ∧
    tried (afterEmpty 100 0)=some (0,100,.no) ∧
    examine .uncovered (afterEmpty 100 0)=some .no ∧
    tried (afterEmpty 0 100)=some (0,0,.yes) ∧
    examine .uncovered (afterEmpty 0 100)=some .no ∧
    figures (afterEmpty 0 100)=some [100,0,0,100,100,0,0] ∧
    tried (afterEmpty 0 0) {Presentation.Tried.Tests.witness with reason:=.technical}=none := by
  repeat' first | apply And.intro | rfl

def emptyFile (t : Moment := ⟨6,1⟩) (z := 100) : Failure :=
  let p := Presentation.Tried.Tests.witness t
  ⟨{p with instruction:={p.instruction with presented:=z}},"current",.yes⟩

def tested (f : File) (i := emptyFile) :=
  (attempt .uncovered f i).map fun x => (x.left,x.available,x.limits.block.hi)

theorem receiptBeforeBank :
    tested (afterEmpty 0 0)=some (100,0,100) ∧
    tested (afterEmpty 100 0)=some (100,100,0) ∧
    tested (afterEmpty 0 100)=some (100,100,0) ∧
    tested (afterEmpty 0 0) {emptyFile with sameAccount:=.unknown}=none ∧
    tested (afterEmpty 0 0) {emptyFile with title:="savings"}=none ∧
    tested (afterEmpty 0 0) {emptyFile with paper:={emptyFile.paper with reason:=.technical}}=none ∧
    tested (received [receipt]) (emptyFile ⟨6,2⟩ 100)=none ∧
    tested (received [receipt]) (emptyFile ⟨6,2⟩ 70)=some (70,70,0) := by
  repeat' first | apply And.intro | rfl

def replaced : File :=
  let f := received [receipt]
  let x := {letter with what:={letter.what with amount:=49}}
  {f with docket:={f.docket with papers:=fun k => if k=32 then some x else none}}

def copied (changeTitle : Bool) :=
  let copy := {letter with uid:=38}
  let e := {receipt with uid:=39,time:=⟨6,2⟩,what:=.delivery 38 2}
  let a := {item 0 first with
    entries:=[receipt,e],
    papers:=fun k => if k=32 then some letter else if k=38 then some copy else none}
  let f := debts second a
  if changeTitle then {f with inventory:={f.inventory with
    filings:=[entry a receipt,{entry a e with title:="renamed"}]}}
  else f

def transfers (distinct : Bool) :=
  let one := paid false 25 70 ⟨6,2⟩
  let two := paid false 25 71 ⟨6,3⟩
  let a := {item 0 noOther with entries:=[one,two]}
  let f := pair a
  if distinct then {f with inventory:={f.inventory with
    filings:=[entry a one,{entry a two with title:="another transfer"}]}}
  else f

theorem replacement :
    figures replaced=none ∧ figures (copied false)=none ∧ figures (copied true)=none ∧
    figures (transfers false)=none ∧ figures (transfers true)=some [100,50,0,50,0,50,50] := by
  repeat' first | apply And.intro | rfl

end Dogma.Secondary.Means.Instant.Several.Tests
