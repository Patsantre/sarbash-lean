import Dogma.LaterPapersLoss

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
namespace Dogma.Personal.LaterPapers.Tests
open Transfer Papers.Listing
open Transfer.Collateral (Case)
open Papers.Listing.Delay (Pact Allegation)



def paid : Moment := ⟨5,1⟩
def fund : Fund :=
  let f := credit 60
  {f with
    move := {f.move with date := paid}
    paid := {f.paid with delivery := {f.paid.delivery with time := paid}}}
def b : Case := ⟨.literal,fund,⟨90,10,0,0,0⟩,⟨50,10,0,0,0⟩,[],⟨7,0⟩⟩
def main : Sheet := ⟨11,1,fund.primary.b,.main⟩
def extra : Sheet := ⟨12,1,fund.primary.b,.extra 9⟩
def file : Papers.Listing.File := ⟨[main,extra],.yes⟩
def pact : Pact := ⟨100,(1,2),.ownText,⟨2,1⟩,⟨6,0⟩,some 7,.yes⟩
def original : Allegation := ⟨100,11,⟨6,1⟩,⟨6,0⟩,2,1,9,.yes⟩
def old (p : Option Pact) (e := original) (es : List Visit := []) :=
  Delay.possible b file es e p
def hand (t : Moment) : Visit := ⟨21,11,t,⟨1,2,100,5,main⟩⟩
def later := {pact with agreed := ⟨5,2⟩}

theorem original1213 :
    old (some pact) = some ([main],7) ∧
    old (some {pact with form := .separate 33}) = some ([main],7) ∧
    old (some {pact with limit := ⟨6,1⟩}) = some ([main],0) ∧
    old (some {pact with parties := (0,2)}) = none ∧
    old (some {pact with effective := .unknown}) = none ∧
    old (some later) = none ∧
    old (some {pact with form := .separate 100}) = none := by
  repeat' first | apply And.intro | rfl

theorem original1214 :
    old none = some ([main],9) ∧
    old none original [hand ⟨6,0⟩] = some ([],0) ∧
    old none original [hand ⟨6,2⟩] = some ([],9) ∧
    old none {original with against := 0} = none ∧
    old none {original with related := .no} = some ([main],0) ∧
    old none {original with related := .unknown} = none ∧
    old none {original with atTime := ⟨6,0⟩} = some ([main],0) ∧
    Delay.possible b {file with complete := .unknown} [] original none = none ∧
    (dossier b .exposition file []).map Prod.snd = some (.remaining [main,extra]) ∧
    (dossier b .quotation file []).map Prod.snd = some (.remaining [main]) ∧
    old none {original with paper := 12} = none ∧
    old (some pact) {original with paper := 12} = none := by
  repeat' first | apply And.intro | rfl

def duty : Duty := ⟨made fund,1,2,100,5⟩
def base : Input := ⟨b,.exposition,file,[],.yes,⟨6,0⟩,none⟩
def fixed (p : Pact) : Input := {base with agreement := some ⟨p,none⟩}
def loss : Episode := ⟨100,2,1,⟨6,1⟩,[11],9,3,.yes⟩
def second := {loss with papers := [12]}
def both := {loss with papers := [11,12]}
def delivered (p : Sheet) (u : Key) (t : Moment) (w := Way.personal) : Service :=
  ⟨⟨u,11,t,⟨1,2,100,5,p⟩⟩,w⟩
def one := delivered main 21 ⟨5,4⟩
def two := delivered extra 22 ⟨5,5⟩
def showAt (x : Input) (e := loss) (k := Silence.unresolved) :=
  ((state x x.b.cut).map Snapshot.left,(claim x e k).map Prod.snd)
def balance (x : Input) (e := loss) (k := Silence.unresolved) :=
  (claim x e k).map fun a => a.2.2
def usual := Rule.usual ⟨6,0⟩
def snap (r : Rule) (ps : List Sheet) : Snapshot := ⟨duty,r,ps⟩

theorem born :
    arise {b with cut := ⟨5,0⟩} = none ∧
    arise {b with cut := paid} = some duty ∧
    duty.right.date = paid ∧ duty.right.successor.units = 60 ∧ duty.right.held = 40 ∧
    duty.right.terms.security = some 9 ∧
    state base paid = some (snap usual [main,extra]) ∧
    state {base with events := [one,two]} paid = some (snap usual [main,extra]) ∧
    state {base with events := [one,two]} b.cut = some (snap usual []) ∧
    arise {b with payment := {fund with active := false}} = none ∧
    arise {b with payment := {fund with paid := {fund.paid with attributed := 0}}} = none ∧
    arise {b with clauses := [Exceptions.pd .documents]} = none ∧
    Transfer.Collateral.titleOf {b with clauses := [Exceptions.pd .documents]} = some duty.right := by
  repeat' first | apply And.intro | rfl


theorem retained :
    let q := {base with view := .quotation}
    let harm := {loss with covered := 0}
    showAt q harm = (some [main],some (.withoutPact,9)) ∧
    showAt {q with events := [delivered main 21 ⟨6,0⟩]} harm = (some [],some (.withoutPact,0)) ∧
    showAt {q with events := [delivered main 21 ⟨6,2⟩]} harm = (some [],some (.withoutPact,9)) ∧
    showAt {fixed pact with view := .quotation} harm = (some [main],some (.fixed 7,7)) ∧
    balance q second = none ∧
    state {base with view := .printed} b.cut = none := by
  dsimp only
  repeat' first | apply And.intro | rfl


theorem changed :
    old (some later) = none ∧
    showAt (fixed later) = (some [main,extra],some (.fixed 7,7)) ∧
    showAt (fixed {later with form := .separate 33,parties := (2,1)}) second =
      (some [main,extra],some (.fixed 7,7)) ∧
    showAt (fixed {later with limit := ⟨6,1⟩}) second = (some [main,extra],some (.fixed 7,0)) ∧
    old none {original with paper := 12} = none ∧
    showAt base {second with covered := 0} = (some [main,extra],some (.withoutPact,9)) ∧
    showAt (fixed pact) second = (some [main,extra],some (.fixed 7,7)) ∧
    balance (fixed {later with parties := (0,2)}) = none ∧
    balance (fixed {later with id := 101}) = none ∧
    balance (fixed {later with form := .separate 100}) = none ∧
    balance (fixed {later with effective := .unknown}) = none ∧
    balance (fixed {later with effective := .conflict}) = none := by
  repeat' first | apply And.intro | rfl

theorem eachSheet :
    showAt {base with events := [one]} second = (some [extra],some (.withoutPact,6)) ∧
    showAt {base with events := [one]} loss = (some [extra],some (.withoutPact,0)) ∧
    showAt {base with events := [two]} loss = (some [main],some (.withoutPact,6)) ∧
    showAt {base with events := [two]} second = (some [main],some (.withoutPact,0)) ∧
    showAt {fixed later with events := [one]} second = (some [extra],some (.fixed 7,7)) ∧
    showAt {fixed later with events := [two]} loss = (some [main],some (.fixed 7,7)) ∧
    showAt {base with events := [one,two]} both = (some [],some (.withoutPact,0)) ∧
    showAt {fixed later with events := [one,two]} both = (some [],some (.fixed 7,0)) ∧
    showAt base both = (some [main,extra],some (.withoutPact,6)) ∧
    showAt (fixed later) both = (some [main,extra],some (.fixed 7,7)) := by
  repeat' first | apply And.intro | rfl



def details : Term :=
  ⟨{later with form := .separate 33,limit := ⟨6,2⟩,fixed := none},some .courier⟩
def agreed : Input := {base with agreement := some details}
def firstGood := {one with way := .courier}
def secondGood := {two with way := .courier}
def wrongWay : Input := {agreed with events := [firstGood,two]}
def rightWay : Input := {agreed with events := [firstGood,secondGood]}
def afterDue := {second with atTime := ⟨6,3⟩}
def delayed (x : Input) (t : Moment) (p := extra) :=
  (state x t).map fun s => late s t p

theorem newDeadline :
    state agreed paid = some (snap usual [main,extra]) ∧
    state agreed ⟨5,2⟩ = some (snap (.agreed details) [main,extra]) ∧
    delayed base ⟨6,0⟩ = some false ∧ delayed base ⟨6,1⟩ = some true ∧
    delayed agreed ⟨6,1⟩ = some false ∧ delayed agreed ⟨6,2⟩ = some false ∧
    delayed agreed ⟨6,3⟩ = some true ∧
    delayed {agreed with agreement := some {details with pact := {details.pact with limit := ⟨6,0⟩}}}
      ⟨6,1⟩ = some true ∧
    balance agreed afterDue = none ∧
    balance agreed second .retainLoss = some 0 ∧
    balance agreed afterDue .retainLoss = some 6 ∧
    balance {fixed later with agreement := some {details with pact := {details.pact with fixed := some 7}}}
      afterDue = some 7 := by
  repeat' first | apply And.intro | rfl

theorem method :
    state wrongWay b.cut = some (snap (.agreed details) [extra]) ∧
    state rightWay b.cut = some (snap (.agreed details) []) ∧
    delayed wrongWay ⟨6,3⟩ = some true ∧
    delayed rightWay ⟨6,3⟩ = some false ∧
    delayed wrongWay ⟨6,3⟩ main = some false ∧
    delayed {wrongWay with agreement := none} ⟨6,3⟩ = some false ∧
    delayed {wrongWay with agreement := some {details with way := none}} ⟨6,3⟩ = some false ∧
    showAt wrongWay afterDue .retainLoss = (some [extra],some (.supplementary,6)) ∧
    showAt rightWay afterDue .retainLoss = (some [],some (.supplementary,0)) ∧
    delayed {agreed with events := [delivered extra 23 ⟨5,2⟩]} ⟨6,3⟩ = some true ∧
    delayed {agreed with
      events := [delivered extra 23 ⟨5,2⟩]
      agreement := some {details with pact := {details.pact with agreed := ⟨5,3⟩}}} ⟨6,3⟩ = some false := by
  repeat' first | apply And.intro | rfl

def tooLate : Term := ⟨{later with agreed := ⟨6,2⟩,limit := ⟨7,0⟩},some .courier⟩
def afterBreach : Input := {base with agreement := some tooLate,events := [one]}

theorem noBackdating :
    state afterBreach b.cut = none ∧
    claim afterBreach second .unresolved =
      some (snap usual [extra],.withoutPact,6) ∧
    balance afterBreach afterDue = none ∧
    balance (fixed {later with limit := paid}) = none ∧
    balance {base with ordinary := ⟨5,0⟩} = none ∧
    balance (fixed {later with agreed := ⟨6,0⟩}) = some 7 ∧
    balance (fixed {later with agreed := ⟨6,1⟩,limit := ⟨6,3⟩}) = none ∧
    balance (fixed {later with agreed := ⟨6,2⟩,effective := .unknown}) = some 6 := by
  repeat' first | apply And.intro | rfl

def cureAt (t : Moment) := {base with events := [one,delivered extra 22 t]}
theorem chronology :
    showAt (cureAt ⟨6,0⟩) second = (some [],some (.withoutPact,0)) ∧
    showAt (cureAt ⟨6,1⟩) second = (some [],some (.withoutPact,0)) ∧
    report (cureAt ⟨6,2⟩) second .unresolved =
      (some (snap usual []),some (snap usual [extra],.withoutPact,6)) ∧
    showAt (cureAt ⟨7,1⟩) second = (some [extra],some (.withoutPact,6)) ∧
    balance base {second with atTime := ⟨7,1⟩} = none ∧
    balance base {second with atTime := ⟨5,0⟩} = none ∧
    balance base {second with atTime := ⟨6,0⟩} = some 0 := by
  repeat' first | apply And.intro | rfl

theorem oneDamage :
    balance base {both with covered := 0} = some 9 ∧
    balance base both = some 6 ∧
    balance base {both with papers := [12,11]} = some 6 ∧
    balance base {both with covered := 9} = some 0 ∧
    balance base {both with covered := 12} = some 0 ∧
    balance base {both with gross := 0} = some 0 ∧
    balance base {both with related := .no} = some 0 ∧
    balance base {both with related := .unknown} = none ∧
    balance base {both with related := .conflict} = none ∧
    balance base {both with against := 0} = none ∧
    balance base {both with claimant := 0} = none ∧
    balance base {both with basis := 101} = none ∧
    balance base {both with papers := [11,11]} = none ∧
    balance base {both with papers := []} = none ∧
    balance base {both with papers := [11,13]} = none := by
  repeat' first | apply And.intro | rfl

def attempt (a : Service) := showAt {base with events := [one,a]} second
def left12 := (some [extra],some (Ground.withoutPact,6))



theorem adversarial :
    attempt (delivered main 22 ⟨5,5⟩) = left12 ∧
    attempt (delivered {extra with edition := 2} 22 ⟨5,5⟩) = left12 ∧
    attempt (delivered {extra with testifies := .extra 8} 22 ⟨5,5⟩) = left12 ∧
    attempt (delivered {extra with testifies := .endorsement} 22 ⟨5,5⟩) = left12 ∧
    attempt {two with act := {two.act with deal := 12}} = left12 ∧
    attempt {two with act := {two.act with what := {two.act.what with giver := 0}}} = left12 ∧
    attempt {two with act := {two.act with what := {two.act.what with recipient := 0}}} = left12 ∧
    attempt {two with act := {two.act with what := {two.act.what with basis := 7}}} = left12 ∧
    attempt {two with act := {two.act with what := {two.act.what with receipt := 6}}} = left12 ∧
    showAt {base with events := [delivered extra 22 paid,one]} second = left12 ∧
    showAt {base with events := [delivered extra 22 ⟨5,0⟩,one]} second = left12 ∧
    balance {base with events := [two,one]} = none ∧
    balance {wrongWay with events := [firstGood,delivered extra 21 ⟨5,5⟩]} afterDue .retainLoss = none ∧
    balance {base with events := [delivered main 5 ⟨5,2⟩]} = none ∧
    balance {base with recorded := .unknown} = none ∧
    balance {base with file := {file with complete := .unknown}} = none ∧
    balance {base with file := ⟨[main,main],.yes⟩} = none ∧
    balance {base with file := ⟨[main,{extra with testifies := .extra 8}],.yes⟩} = none := by
  repeat' first | apply And.intro | rfl


theorem witnesses :
    Allowed {base with events := [one]} second .unresolved (snap usual [extra]) .withoutPact 6 ∧
    Allowed wrongWay afterDue .retainLoss (snap (.agreed details) [extra]) .supplementary 6 ∧
    Allowed (fixed later) both .unresolved (snap (.agreed ⟨later,none⟩) [main,extra]) (.fixed 7) 7 := by
  exact ⟨(claim_iff ..).mp rfl,(claim_iff ..).mp rfl,(claim_iff ..).mp rfl⟩

theorem recovered :
    claim wrongWay afterDue .retainLoss = some (snap (.agreed details) [extra],.supplementary,6) ∧
    claim {base with events := [one]} second .unresolved = some (snap usual [extra],.withoutPact,6) :=
  ⟨(claim_iff ..).mpr witnesses.2.1,(claim_iff ..).mpr witnesses.1⟩

end Dogma.Personal.LaterPapers.Tests
