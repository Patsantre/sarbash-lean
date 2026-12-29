import Dogma.PaperCureCourt



set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
namespace Dogma.Personal.PaperCure.Tests
open LaterPapers Papers.Listing

def t (d i : Nat) : Moment := ⟨d,i⟩
def f := Transfer.credit 20
def doc (id : Key) (what : Subject) : Sheet := ⟨id,1,f.primary.b,what⟩
def first := doc 1 .main
def last := doc 2 (.extra 9)
def base : Input :=
  ⟨⟨.literal,f,⟨100,0,0,0,0⟩,⟨20,0,0,0,0⟩,[],t 7 0⟩,
   .exposition,⟨[first,last],.yes⟩,[],.yes,t 4 0,none⟩
def hand (p : Sheet) (uid : Key) (when : Moment) : Service :=
  ⟨⟨uid,11,when,⟨1,2,100,5,p⟩⟩,.courier⟩
def early := hand first 41 (t 3 1)
def delivery (when : Moment) := {base with events := [early,hand last 42 when]}
def missingLast := {base with events := [early]}
def duty : Duty := ⟨Transfer.made f,1,2,100,5⟩
def old (ps : List Sheet) : Snapshot := ⟨duty,.usual (t 4 0),ps⟩
def expense : Episode := ⟨100,2,1,t 5 1,[2],7,0,.yes⟩
def both := {expense with papers := [1,2]}
def narrow : Reading := ⟨.atExpense,.unknown,.unresolved⟩
def history : Reading := ⟨.fromDelay,.unknown,.unresolved⟩
def preserve := {history with keepPast := .yes}
def exclude := {history with keepPast := .no}
def askLoss (x : Input) (e := expense) (k := history) :=
  (examine x e .original k).map Finding.sum

def pact : Term :=
  ⟨⟨100,(1,2),.separate 201,t 4 1,t 6 0,some 9,.yes⟩,some .courier⟩
def deadlineOnly := {pact with pact := {pact.pact with fixed := none},way := none}
def withTerm (x : Input) (a := deadlineOnly) := {x with agreement := some a}
def agreed (a : Term) (ps : List Sheet) : Snapshot := ⟨duty,.agreed a,ps⟩
def current (x : Input) (u : Moment) := (clock x u).map fun s => late s u last
def onContract (x : Input) (e := expense) (k := history) :=
  (examine x e .contract k).map fun r => (r.ground,r.sum)



theorem replay1213 :
    state (withTerm base pact) (t 4 0) = some (old [first,last]) ∧
    state (withTerm base pact) (t 5 0) = none ∧
    state (withTerm base pact) base.b.cut = none ∧
    claim (withTerm base pact) {both with atTime := t 6 1} .unresolved = none ∧
    duty.right.date = t 2 1 ∧ duty.right.held = 80 ∧ duty.right.successor.units = 20 := by
  repeat' first | apply And.intro | rfl

theorem replay1214 :
    state (delivery (t 5 0)) (t 4 1) = some (old [last]) ∧
    late (old [last]) (t 4 1) last = true ∧
    report (delivery (t 5 0)) expense .unresolved =
      (some (old []),some (old [],.withoutPact,0)) ∧
    report (delivery (t 5 1)) expense .unresolved =
      (some (old []),some (old [],.withoutPact,0)) ∧
    report (delivery (t 5 2)) expense .unresolved =
      (some (old []),some (old [last],.withoutPact,7)) ∧
    claim base {both with covered := 2} .unresolved =
      some (old [first,last],.withoutPact,5) := by
  repeat' first | apply And.intro | rfl

theorem extension :
    clock (withTerm missingLast) (t 4 0) = some (old [last]) ∧
    current (withTerm missingLast) (t 4 0) = some false ∧
    clock (withTerm missingLast) (t 4 1) = some (agreed deadlineOnly [last]) ∧
    current missingLast (t 4 1) = some true ∧
    current (withTerm missingLast) (t 4 1) = some false ∧
    current (withTerm missingLast) (t 5 1) = some false ∧
    current (withTerm missingLast) (t 6 0) = some false ∧
    current (withTerm missingLast) (t 6 1) = some true ∧
    missed (withTerm missingLast) duty.right (.usual (t 4 0)) (t 4 1) last = true ∧
    clock (withTerm (delivery (t 4 1))) (t 4 1) = some (agreed deadlineOnly []) ∧
    askLoss (withTerm (delivery (t 4 1))) expense preserve = some 7 ∧
    askLoss (withTerm (delivery (t 4 0))) expense preserve = some 0 := by
  repeat' first | apply And.intro | rfl

def renewed := withTerm (delivery (t 5 0))
def stillDue := withTerm (delivery (t 5 2))

theorem pastSeparate :
    askLoss renewed = none ∧
    askLoss renewed expense preserve = some 7 ∧
    askLoss renewed expense exclude = some 0 ∧
    askLoss stillDue expense preserve = some 7 ∧
    askLoss stillDue expense exclude = some 0 ∧
    askLoss stillDue expense {preserve with lens := .atExpense} = some 0 ∧
    askLoss renewed expense {history with keepPast := .conflict} = none ∧
    askLoss renewed {expense with related := .no} preserve = some 0 ∧
    askLoss renewed {expense with related := .unknown} preserve = none ∧
    onContract renewed = none ∧
    onContract renewed expense {history with silence := .retainLoss} = some (.supplementary,0) ∧
    askLoss (withTerm missingLast pact) expense preserve = some 7 ∧
    onContract (withTerm missingLast pact) = some (.fixed 9,0) := by
  repeat' first | apply And.intro | rfl




def laterPact := {deadlineOnly with pact := {deadlineOnly.pact with agreed := t 4 2}}
def accrued := {expense with atTime := t 4 1}
def shifted := withTerm missingLast laterPact
def beforePact := {shifted with b := {shifted.b with cut := t 4 1}}

theorem accruedSeparate :
    current beforePact (t 4 1) = some true ∧
    current shifted (t 4 1) = some true ∧
    current shifted (t 4 2) = some false ∧
    askLoss beforePact accrued history = some 7 ∧
    askLoss shifted accrued history = none ∧
    askLoss shifted accrued preserve = some 7 ∧
    askLoss shifted accrued exclude = some 0 ∧
    askLoss shifted accrued {preserve with lens := .atExpense} = some 7 ∧
    onContract shifted accrued {history with silence := .retainLoss} = none ∧
    onContract (withTerm missingLast pact) {expense with atTime := t 4 0} = none := by
  repeat' first | apply And.intro | rfl

def own := inForm pact .ownText
def later := {both with atTime := t 6 1}
def byParty := {pact with pact := {pact.pact with parties := (2,1)}}
def bad (p : Delay.Pact) := clock (withTerm base ⟨p,pact.way⟩) (t 5 0)

theorem twoForms :
    onContract (withTerm base pact) {later with atTime := t 6 0} = some (.fixed 9,0) ∧
    onContract (withTerm base pact) later = some (.fixed 9,9) ∧
    onContract (withTerm base own) later = some (.fixed 9,9) ∧
    onContract (withTerm base byParty) later = some (.fixed 9,9) ∧
    onContract (withTerm base pact) {later with related := .unknown,covered := 7} =
      some (.fixed 9,9) ∧
    askLoss (withTerm base own) expense preserve = some 7 ∧
    askLoss (withTerm base pact) expense preserve = some 7 ∧
    onContract (withTerm base deadlineOnly) later {history with silence := .retainLoss} =
      some (.supplementary,7) ∧
    bad {pact.pact with parties := (0,2)} = none ∧
    bad {pact.pact with id := 101} = none ∧
    bad {pact.pact with form := .separate 100} = none ∧
    bad {pact.pact with effective := .unknown} = none ∧
    bad {pact.pact with effective := .conflict} = none ∧
    bad {pact.pact with limit := t 4 0} = none := by
  repeat' first | apply And.intro | rfl

def byHand (u : Moment) :=
  withTerm {missingLast with events := [early,{hand last 42 u with way := .personal}]} pact

theorem hands :
    clock (byHand (t 4 0)) base.b.cut = some (agreed pact []) ∧
    clock (byHand (t 4 1)) base.b.cut = some (agreed pact [last]) ∧
    clock (withTerm (delivery (t 4 1)) pact) base.b.cut = some (agreed pact []) ∧
    current (byHand (t 4 1)) (t 6 1) = some true ∧
    askLoss (byHand (t 4 0)) expense preserve = some 0 ∧
    askLoss (byHand (t 4 1)) expense preserve = some 7 := by
  repeat' first | apply And.intro | rfl

theorem changeOneFact :
    examine (delivery (t 5 0)) expense .original history =
      some ⟨old [],old [],.ordinary,.withoutPact,7⟩ ∧
    examine (delivery (t 5 2)) expense .original history =
      some ⟨old [],old [last],.ordinary,.withoutPact,7⟩ ∧
    askLoss (delivery (t 5 0)) expense narrow = some 0 ∧
    askLoss (delivery (t 5 2)) expense narrow = some 7 ∧
    askLoss (delivery (t 5 1)) expense narrow = some 0 ∧
    askLoss (delivery (t 5 1)) = some 7 ∧
    askLoss (delivery (t 4 0)) = some 0 ∧
    askLoss (delivery (t 4 1)) = some 7 ∧
    askLoss missingLast {expense with atTime := t 4 0} = some 0 ∧
    askLoss missingLast {expense with atTime := t 4 1} = some 7 ∧
    askLoss (delivery (t 5 0)) {expense with related := .no} = some 0 := by
  repeat' first | apply And.intro | rfl

theorem divergence :
    OriginalDelay (delivery (t 5 0)) expense (old []) ∧
    ∀ p : Sheet, p.id ∈ expense.papers → Needed (delivery (t 5 0)) p →
      Handed (delivery (t 5 0)) duty.right (.usual (t 4 0)) expense.atTime p := by
  have h := (afterCure_iff (delivery (t 5 0)) expense (old []) (old []) 7 rfl
      (by decide) history).mp ⟨changeOneFact.1,rfl⟩
  exact ⟨h.2.2.2.1,h.2.2.2.2.2.2⟩

def cost := {both with gross := 9,covered := 3}
def delayedPair := {base with events := [hand first 41 (t 4 2), hand last 42 (t 5 0)]}

theorem challenge :
    askLoss delayedPair cost = some 6 ∧
    askLoss delayedPair {cost with papers := [2,1]} = some 6 ∧
    askLoss delayedPair {cost with papers := [2,2]} = none ∧
    askLoss delayedPair {cost with papers := [2,3]} = none ∧
    askLoss delayedPair {cost with related := .unknown} = none ∧
    askLoss delayedPair {cost with related := .conflict} = none ∧
    askLoss delayedPair {cost with related := .no} = some 0 ∧
    askLoss delayedPair {cost with covered := 9} = some 0 ∧
    askLoss delayedPair {cost with covered := 12} = some 0 ∧
    askLoss delayedPair {cost with against := 0} = none ∧
    askLoss delayedPair {cost with basis := 101} = none ∧
    askLoss missingLast {cost with papers := [1]} = some 0 ∧
    askLoss {delayedPair with view := .quotation} expense = none ∧
    askLoss {delayedPair with recorded := .unknown} = none ∧
    askLoss {base with events := [early,hand last 41 (t 5 2)]} = none ∧
    askLoss {base with events := [early,hand {last with edition := 2} 42 (t 4 0)]} = some 7 ∧
    askLoss {base with events := [early,hand last 42 (t 7 1)]} = some 7 ∧
    askLoss delayedPair {cost with atTime := t 7 1} = none ∧
    clock {delayedPair with b := {base.b with clauses := [Exceptions.pd .documents]}}
      base.b.cut = none := by
  repeat' first | apply And.intro | rfl

def motion (n : Nat) : Item Motion := ⟨61,11,t 5 3,⟨71,100,5,2,1,n⟩⟩
def judgment (n : Nat) : Item Ruling := ⟨62,11,t 6 2,⟨61,n⟩⟩
def demand (n : Nat) : Docket := ⟨71,cost,.original,some (motion n),none⟩
def decided (n : Nat) := {demand 4 with decision := some (judgment n)}
def noPlea := {demand 4 with request := none}
def openLink := {demand 4 with expense := {cost with related := .unknown}}
def heard (d : Docket) := award delayedPair d history
def cap (d : Docket) := room delayedPair d history

theorem prayerAndAward :
    filed delayedPair openLink = some (some 4) ∧ cap openLink = none ∧
    filed delayedPair noPlea = some none ∧ cap noPlea = some 0 ∧
    heard noPlea = some none ∧
    filed delayedPair (demand 4) = some (some 4) ∧ cap (demand 4) = some 4 ∧
    cap (demand 11) = some 6 ∧
    canGrant delayedPair (demand 4) history 4 = some true ∧
    canGrant delayedPair (demand 4) history 5 = some false ∧
    heard (demand 4) = some none ∧
    heard (decided 4) = some (some 4) ∧
    heard (decided 2) = some (some 2) ∧
    heard (decided 0) = some (some 0) ∧
    heard (decided 5) = none ∧
    heard {noPlea with decision := some (judgment 4)} = none ∧
    heard {demand 4 with decision := some ⟨62,11,t 7 1,⟨61,4⟩⟩} = none ∧
    heard {demand 4 with decision := some ⟨62,11,t 6 2,⟨60,4⟩⟩} = none ∧
    heard {demand 4 with decision := some ⟨62,11,t 5 3,⟨61,4⟩⟩} = none ∧
    heard {demand 4 with request := some ⟨61,11,t 5 3,⟨71,100,5,1,2,4⟩⟩} = none ∧
    heard {demand 4 with loss := 72} = none ∧
    room (withTerm delayedPair pact) {demand 4 with origin := .contract} history = none := by
  repeat' first | apply And.intro | rfl


theorem doubleEntry :
    register delayedPair [decided 4] history = some [(71,some (some 4))] ∧
    register delayedPair [{decided 4 with expense := {cost with papers := [1]}},
      {decided 4 with expense := {cost with papers := [2]}}] history = none ∧
    register (withTerm delayedPair) [decided 4,{demand 4 with origin := .contract}]
      preserve = none := by
  repeat' first | apply And.intro | rfl



theorem witnesses :
    Admissible (delivery (t 5 0)) expense .original history
      ⟨old [],old [],.ordinary,.withoutPact,7⟩ ∧
    Admissible renewed expense .original preserve
      ⟨agreed deadlineOnly [],agreed deadlineOnly [],.kept,.withoutPact,7⟩ ∧
    Admissible renewed expense .original exclude
      ⟨agreed deadlineOnly [],agreed deadlineOnly [],.released,.withoutPact,0⟩ ∧
    Admissible (withTerm base own) later .contract history
      ⟨agreed own [first,last],agreed own [first,last],.revised own,.fixed 9,9⟩ ∧
    JudicialRecord delayedPair (decided 2) history (some 2) := by
  refine ⟨(examine_iff ..).mp ?_,(examine_iff ..).mp ?_,(examine_iff ..).mp ?_,
    (examine_iff ..).mp ?_,(award_iff ..).mp ?_⟩ <;> rfl

theorem recover :
    examine renewed expense .original preserve =
      some ⟨agreed deadlineOnly [],agreed deadlineOnly [],.kept,.withoutPact,7⟩ ∧
    award delayedPair (decided 2) history = some (some 2) :=
  ⟨(examine_iff ..).mpr witnesses.2.1,(award_iff ..).mpr witnesses.2.2.2.2⟩



theorem curedCounterexample :
    ¬ ∀ (x : Input) (e : Episode) (r : Finding),
      examine x e .original history = some r → r.today.left = [] →
      r.atLoss.left = [] → r.sum = 0 := by
  intro h
  have bad := h _ _ _ changeOneFact.1 rfl rfl
  cases bad

end Dogma.Personal.PaperCure.Tests
