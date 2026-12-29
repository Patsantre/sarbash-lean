import Dogma.AstreinteMethodConduct
import Dogma.AstreintePortionTests



set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Dogma.Redress.Nature.Choice.Act.Method.Tests
open Cut (Entry)
open Cut.Tests (w cashFor loan)
open Portion (Terms Basis)
open Revision

def petition : Filing := ⟨3,4,7,⟨7,3⟩⟩
def blank : Terms := ⟨.full,true,fun _ => none⟩
def own : Terms := {blank with mode := fun _ => some .voluntary}
def seizure : Terms := {blank with mode := fun _ => some .enforced}
def grace := Moment.mk 10 3
def time := Moment.mk 10 4
def noFeeOrder := {Act.Tests.noMoney ⟨8,4⟩ 99 with forceAfter := some grace}
def withFee := {Act.Tests.r with forceAfter := some grace}
def thingRow : Entry := ⟨41,4,time,⟨7,2,3,.thing 1,1⟩⟩
def bare := Cut.Tests.confirm (cashFor noFeeOrder [] time) thingRow
def detail (r : Record) (k : ModeOfReceipt) := {r with delivered := some ⟨thingRow,k⟩}
def received (v f u n : Nat) : Report :=
  ⟨⟨⟨⟨1,0,0⟩,v,f,some time,some time,true,false,false,false⟩,n,⟨0,n,0⟩⟩,u⟩
def waiting (effective : Bool) (n : Nat) : Report :=
  ⟨⟨⟨⟨0,1,0⟩,0,0,none,none,effective,true,effective,false⟩,n,⟨0,n,0⟩⟩,0⟩

theorem bareReceipt :
    Cut.run w bare noFeeOrder = some ((true,false,some .voluntary,0),⟨0,0,0⟩) ∧
    Cut.run w bare (detail noFeeOrder .enforced) = some ((true,false,some .enforced,0),⟨0,0,0⟩) ∧
    run w blank bare noFeeOrder = some (received 0 0 1 0) ∧
    run w own bare noFeeOrder = run w blank bare noFeeOrder ∧
    run w blank bare (detail noFeeOrder .voluntary) = some (received 1 0 0 0) ∧
    run w blank bare (detail noFeeOrder .enforced) = some (received 0 1 0 0) ∧
    run w blank {bare with given := none} (detail noFeeOrder .enforced) =
      some (received 0 1 0 0) ∧
    run w blank {bare with given := none} noFeeOrder =
      some {waiting true 0 with answer := ⟨⟨⟨0,1,0⟩,0,0,none,none,true,true,true,true⟩,0,⟨0,0,0⟩⟩} := by
  repeat' first | apply And.intro | rfl

theorem thingClock :
    run w blank {bare with t := ⟨8,3⟩} withFee = some (waiting false 0) ∧
    run w blank {bare with t := ⟨8,4⟩} withFee = some (waiting true 0) ∧
    run w blank {bare with t := ⟨8,4⟩} {withFee with effective := none} = some (waiting false 0) ∧
    run w blank {bare with t := grace} (detail withFee .enforced) = some (waiting true 11) ∧
    run w blank {bare with t := grace} (detail withFee .voluntary) = some (waiting true 11) ∧
    run w blank bare withFee = some (received 0 0 1 11) ∧
    run w blank bare (detail withFee .voluntary) = some (received 1 0 0 11) ∧
    run w blank bare (detail withFee .enforced) = some (received 0 1 0 11) ∧
    run w blank {bare with t := ⟨15,1⟩} (detail withFee .enforced) = some (received 0 1 0 11) ∧
    run w blank {bare with t := ⟨15,1⟩} withFee = some (received 0 0 1 11) := by
  repeat' first | apply And.intro | rfl

def atLimit := {withFee with forceAfter := some time}
def conflict := {withFee with delivered := some ⟨{thingRow with uid := 42},.voluntary⟩}
def lateConflict := {withFee with delivered := some ⟨{thingRow with time := ⟨11,0⟩},.voluntary⟩}

theorem challengeThing :
    run w blank bare (detail atLimit .enforced) = none ∧
    run w blank bare atLimit = some (received 0 0 1 11) ∧
    run w blank bare (detail atLimit .voluntary) = some (received 1 0 0 11) ∧
    run w {blank with collection := false} bare (detail withFee .enforced) = none ∧
    run w blank bare (detail {withFee with forceAfter := none} .enforced) = none ∧
    run w blank bare conflict = none ∧
    run w blank bare lateConflict = some (received 0 0 1 11) ∧
    run w blank {bare with t := ⟨11,0⟩} lateConflict = none ∧
    run w blank {bare with given := some {thingRow with uid := 22}} withFee = none ∧
    run w blank {bare with given := some {thingRow with what := {thingRow.what with recipient := 4}}}
      withFee = none ∧
    run w blank {bare with cash := [Act.Tests.bank 41 10 2 1]} withFee = none ∧
    run w blank bare (Cut.closing withFee (some time)) = none ∧
    run w blank bare (Cut.Tests.completed withFee time) = none ∧
    run w blank bare (Cut.Tests.withoutMotion withFee) = none := by
  repeat' first | apply And.intro | rfl

def first := Moment.mk 10 1
def prior := Moment.mk 12 3
def last := Moment.mk 12 4
def two : Entry := ⟨61,4,first,⟨7,2,3,.money 1,2⟩⟩
def five : Entry := ⟨62,4,last,⟨7,2,3,.money 1,5⟩⟩
def seven : Entry := Act.Tests.bank 63 11 3 7
def forward : Cash := [two,seven,five]
def reverse : Cash := [{five with time := first},seven,{two with time := last}]
def mixed : Terms :=
  {blank with mode := fun e => if e.uid = 61 then some .voluntary else some .enforced}
def swap : Terms :=
  {blank with mode := fun e => if e.uid = 61 then some .enforced else some .voluntary}
def hidden : Terms := {mixed with mode := fun e => if e.uid = 61 then some .voluntary else none}
def stop (p : Terms) : Terms := {p with basis := .first}
def go (t : Moment) (xs : Cash) (p := mixed) (r := loan) := run w p (cashFor loan xs t) r

def piece (v f u left : Nat) (d : Option Moment) (n paid unpaid : Nat) : Report :=
  ⟨⟨⟨⟨v+f+u,left,0⟩,v,f,none,d,true,true,true,true⟩,n,⟨paid,unpaid,0⟩⟩,u⟩
def done (v f u : Nat) (d : Moment) (n rest : Nat) : Report :=
  ⟨⟨⟨⟨7,0,0⟩,v,f,some last,some d,true,false,false,false⟩,n,⟨7,rest,0⟩⟩,u⟩



theorem orders :
    go first forward = some (piece 2 0 0 5 none 11 0 11) ∧
    go first reverse = some (piece 0 5 0 2 none 11 0 11) ∧
    go prior forward = some (piece 2 0 0 5 none 33 7 26) ∧
    go prior reverse = some (piece 0 5 0 2 none 33 7 26) ∧
    go last forward = some (done 2 5 0 last 33 26) ∧
    go last reverse = some (done 2 5 0 last 33 26) ∧
    go ⟨16,1⟩ forward = go last forward ∧ go ⟨16,1⟩ reverse = go last reverse ∧
    go prior forward (stop mixed) = some (piece 2 0 0 5 (some first) 11 7 4) ∧
    go prior reverse (stop mixed) = some (piece 0 5 0 2 (some first) 11 7 4) ∧
    go last forward (stop mixed) = some (done 2 5 0 first 11 4) ∧
    go last reverse (stop mixed) = some (done 2 5 0 first 11 4) ∧
    go ⟨16,1⟩ reverse (stop mixed) = go last reverse (stop mixed) := by
  repeat' first | apply And.intro | rfl

theorem attribution :
    go prior forward swap = some (piece 0 2 0 5 none 33 7 26) ∧
    go last forward swap = some (done 5 2 0 last 33 26) ∧
    go last reverse swap = some (done 5 2 0 last 33 26) ∧
    go last forward (stop swap) = some (done 5 2 0 first 11 4) ∧
    go last forward own = some (done 7 0 0 last 33 26) ∧
    go last forward seizure = some (done 0 7 0 last 33 26) ∧
    go last forward blank = some (done 0 0 7 last 33 26) ∧
    go last reverse blank = some (done 0 0 7 last 33 26) ∧
    go prior reverse hidden = some (piece 0 0 5 2 none 33 7 26) ∧
    go last forward hidden = some (done 2 0 5 last 33 26) ∧
    go last reverse (stop hidden) = some (done 2 0 5 first 11 4) ∧
    Portion.run w hidden (cashFor loan forward last) loan = none := by
  repeat' first | apply And.intro | rfl

def changed (e : Entry) (n : Nat) := {e with what := {e.what with units := n}}
def untilLast := {loan with forceAfter := some last}
def untilPrior := {loan with forceAfter := some prior}
def elsewhere := {five with what := {five.what with forKey := 22}}
def debtOnly : Cash := [two,five]

theorem challengeMoney :
    go last forward mixed untilLast = none ∧
    go last forward mixed untilPrior = some (done 2 5 0 last 33 26) ∧
    go last forward own untilLast = some (done 7 0 0 last 33 26) ∧
    go last forward hidden untilLast = some (done 2 0 5 last 33 26) ∧
    go last forward {mixed with collection := false} = none ∧
    go last forward mixed {loan with forceAfter := none} = none ∧
    go last forward mixed {loan with forceAfter := some ⟨8,3⟩} = none ∧
    go last forward mixed (move loan 10) = some (done 2 5 0 last 22 15) ∧
    go last debtOnly mixed (move loan 12) =
      some ⟨⟨(done 2 5 0 last 33 26).answer.main,0,⟨0,0,0⟩⟩,0⟩ ∧
    go last forward mixed (Cut.Tests.onceAt loan) = some (done 2 5 0 last 11 4) ∧
    go last [two,seven,elsewhere] = some (piece 2 0 0 5 none 33 12 21) ∧
    go last [two,seven,{five with what := {five.what with recipient := 4}}] =
      some (piece 2 0 0 5 none 33 7 26) ∧
    go prior [two,seven,changed five 6] = go prior forward ∧
    go last [two,seven,changed five 6] = none ∧
    go last [two,seven,changed five 4] = some (piece 2 4 0 1 none 33 7 26) ∧
    go last [two,seven,{five with uid := two.uid}] = none ∧
    go last [two,two,five] = none ∧ go last [five,two] = none ∧
    go last [two,{seven with time := first},five] = none ∧
    go last [two,changed seven 12,five] (stop mixed) = none ∧
    go last [two,changed seven 12,five] = some ⟨⟨(done 2 5 0 last 33 26).answer.main,33,⟨12,21,0⟩⟩,0⟩ := by
  repeat' first | apply And.intro | rfl

def noAward := {loan with award := 0}
def strict := {w with moneyFee := false}
def treasury := {loan with x := {loan.x with case := {loan.x.case with route := .treasury}}}
def petitioned (t : Moment) (xs : Cash) := cashFor loan xs t

theorem guard :
    run strict mixed (petitioned last debtOnly) loan = none ∧
    run strict mixed (petitioned last debtOnly) noAward =
      some ⟨⟨(done 2 5 0 last 33 26).answer.main,0,⟨0,0,0⟩⟩,0⟩ ∧
    go last forward mixed treasury = none ∧
    go last forward mixed (Cut.Tests.withoutMotion loan) = none ∧
    go last [{seven with time := ⟨9,1⟩},two,five] = none ∧
    run w mixed {petitioned last forward with deadline := ⟨7,0⟩} loan = none ∧
    run w mixed {petitioned last forward with given := some two} loan = none ∧
    go last debtOnly mixed (Cut.Tests.paid loan five) = none ∧
    go prior forward mixed (Cut.Tests.completed loan last) = go prior forward ∧
    go last forward mixed (Cut.Tests.completed loan last) = none := by
  repeat' first | apply And.intro | rfl

def suit := loan.x.case.suit
def barred := {suit with limits := [.law]}
def lodged : Option Filing := some petition
def blocked : Obstruction := ⟨22,4,7,2,⟨11,1⟩,prior⟩
def caseAt (t : Moment) (xs : Cash) (docs : List Obstruction := [])
    (p := mixed) (f := lodged) := assess w p (petitioned t xs) loan f docs
def interim := piece 2 0 0 5 none 33 7 26
def paid := done 2 5 0 last 33 26



theorem filing :
    exposure w (petitioned ⟨7,2⟩ forward) suit lodged = false ∧
    exposure w (petitioned ⟨7,3⟩ forward) suit lodged = true ∧
    run w mixed (petitioned ⟨7,3⟩ forward) loan = none ∧
    exposure w (petitioned prior forward) suit lodged = true ∧
    Cut.filed w (petitioned prior forward) suit petition.lodged = false ∧
    exposure w (petitioned prior forward) barred lodged = false ∧
    exposure w (petitioned prior forward) suit (some {petition with who := 2}) = false ∧
    exposure w (petitioned prior forward) suit (some {petition with debt := 8}) = false ∧
    exposure w (petitioned prior forward) suit (some {petition with lodged := ⟨7,1⟩}) = false ∧
    caseAt prior forward [] mixed none = some ⟨interim,false,.unknown⟩ ∧
    caseAt prior forward [] mixed (some {petition with lodged := ⟨8,1⟩}) =
      some ⟨interim,false,.unknown⟩ ∧
    caseAt prior forward = some ⟨interim,true,.unknown⟩ ∧
    assess w blank {bare with t := ⟨8,3⟩} noFeeOrder lodged [] =
      some ⟨waiting false 0,true,.unknown⟩ ∧
    assess w blank {bare with t := ⟨8,4⟩} noFeeOrder lodged [] =
      some ⟨waiting true 0,true,.unknown⟩ ∧
    assess w blank bare (detail noFeeOrder .enforced) lodged [] =
      some ⟨received 0 1 0 0,false,.unknown⟩ := by
  repeat' first | apply And.intro | rfl

theorem motives :
    caseAt prior forward [blocked] = some ⟨interim,true,.yes⟩ ∧
    caseAt prior forward [{blocked with actor := 3},{blocked with number := 21},
      {blocked with debt := 8},{blocked with deal := 8},{blocked with certified := last},
      {blocked with occurred := ⟨8,3⟩},{blocked with certified := first}] =
      some ⟨interim,true,.unknown⟩ ∧
    caseAt last forward = some ⟨paid,false,.unknown⟩ ∧
    caseAt last forward [blocked] = some ⟨paid,false,.yes⟩ ∧
    caseAt last forward [{blocked with occurred := last,certified := last}] =
      some ⟨paid,false,.unknown⟩ ∧
    caseAt last forward [blocked] own = some ⟨done 7 0 0 last 33 26,false,.yes⟩ ∧
    caseAt prior forward [] (stop mixed) = some ⟨piece 2 0 0 5 (some first) 11 7 4,true,.unknown⟩ ∧
    caseAt prior reverse = some ⟨piece 0 5 0 2 none 33 7 26,true,.unknown⟩ := by
  repeat' first | apply And.intro | rfl


theorem continuations :
    caseAt prior [two,seven] = caseAt prior forward ∧
    caseAt prior forward = caseAt prior forward [] own ∧
    caseAt prior forward = caseAt prior forward [] hidden ∧
    caseAt ⟨15,0⟩ [two,seven] = some ⟨piece 2 0 0 5 none 66 7 59,true,.unknown⟩ ∧
    caseAt ⟨15,0⟩ forward [] own = some ⟨done 7 0 0 last 33 26,false,.unknown⟩ ∧
    caseAt ⟨15,0⟩ forward [] hidden = some ⟨done 2 0 5 last 33 26,false,.unknown⟩ ∧
    caseAt ⟨15,0⟩ forward = some ⟨paid,false,.unknown⟩ := by
  repeat' first | apply And.intro | rfl


theorem witnesses :
    ReadingAt w blank (Cut.past bare) (Cut.view noFeeOrder time) (received 0 0 1 0) ∧
    ReadingAt w blank (Cut.past bare) (Cut.view (detail withFee .enforced) time) (received 0 1 0 11) ∧
    Describes w mixed (petitioned last forward) loan lodged [] ⟨paid,false,.unknown⟩ ∧
    Describes w (stop mixed) (petitioned last reverse) loan lodged [] ⟨done 2 5 0 first 11 4,false,.unknown⟩ ∧
    Describes w mixed (petitioned prior forward) loan lodged [blocked] ⟨interim,true,.yes⟩ ∧
    Risk w (petitioned prior forward) loan lodged := by
  refine ⟨(result w blank bare noFeeOrder _).mp rfl,
    (result w blank bare (detail withFee .enforced) _).mp rfl,
    (assessment ..).mp rfl,(assessment ..).mp rfl,(assessment ..).mp rfl,?_⟩
  exact (risk_iff (show run w mixed (petitioned prior forward) loan = some interim from rfl) lodged).mp rfl



theorem noInference :
    ¬ ∃ read : Preserve.Matter → Nat, ∀ k z,
      run w blank bare (detail withFee k) = some z → read bare = z.answer.main.voluntary := by
  rintro ⟨read,h⟩
  have a : read bare = 1 := h .voluntary (received 1 0 0 11) rfl
  have b : read bare = 0 := h .enforced (received 0 1 0 11) rfl
  omega

def wire1 : Life.Event := ⟨61,7,10,1,.paid 2 3 2 2⟩
def wire2 : Life.Event := ⟨62,7,12,4,.paid 2 3 2 5⟩
def wire5 : Life.Event := ⟨62,7,10,1,.paid 2 3 2 5⟩
def wire4 : Life.Event := ⟨61,7,12,4,.paid 2 3 2 2⟩
def trace (es : List Life.Event) (t : Moment) (xs : Cash) (p : Terms) :=
  (Archive.applyTo (Portion.Tests.request 12 es) Portion.Tests.opened w p (petitioned t xs)
    loan lodged []).map fun z =>
    (z.1.answer.principal.book.cash,z.1.answer.principal.book.remaining,z.2)

theorem archive :
    trace [wire1] prior forward mixed = .ok (2,5,some ⟨interim,true,.unknown⟩) ∧
    trace [wire5] prior reverse mixed =
      .ok (5,2,some ⟨piece 0 5 0 2 none 33 7 26,true,.unknown⟩) ∧
    trace [wire1,wire2] last forward mixed = .ok (7,0,some ⟨paid,false,.unknown⟩) ∧
    trace [wire5,wire4] last reverse mixed = .ok (7,0,some ⟨paid,false,.unknown⟩) ∧
    trace [wire1,wire2] last forward hidden =
      .ok (7,0,some ⟨done 2 0 5 last 33 26,false,.unknown⟩) ∧
    trace [wire1,wire2] last forward (stop mixed) =
      .ok (7,0,some ⟨done 2 5 0 first 11 4,false,.unknown⟩) ∧
    trace [wire1,wire2] prior forward mixed = .ok (7,0,none) ∧
    trace [wire1] last forward mixed = .ok (2,5,none) ∧
    trace [wire1,wire2] last reverse mixed = .ok (7,0,none) ∧
    (trace [wire1,wire1] prior forward mixed).toOption = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Nature.Choice.Act.Method.Tests
