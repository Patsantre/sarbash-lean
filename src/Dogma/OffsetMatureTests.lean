import Dogma.OffsetMatureProof
import Dogma.OffsetPartyTests

set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 46000

namespace Dogma.Offset.Register.Audit.Catalog.Maturity.Tests
open Trial

def left5 := {a with term := after}
def right5 := {b with term := after}
def third6 := {c with term := .on ⟨6, 0⟩, permittedEarly := true}
def first := act left5 right5 11 32
def second := act left5 right5 16 33
def reverse := act right5 left5 16 33
def licensed := act third6 right5 16 33

def entry (x : Claim) := {lot x x.permittedEarly with setting := none}
def two (g := second) (f := first) : Source :=
  {several f g with entries := [entry left5, entry right5]}
def three := {two licensed with entries := (two licensed).entries ++ [entry third6]}
def tape (g := second) := [received first 45 1, received g 46 2 133]
def pair := [id a.b, id b.b]
def trio := pair ++ [id c.b]
def showAt (s : Source) (es : List Event) (p : Policy := {}) (ns := pair) (t : Moment := ⟨5, 2⟩) :=
  balances s p .either es t ns
def history (s : Source) (es : List Event) (p : Policy := {}) :=
  (review s p .either es ⟨6, 0⟩).map fun rows =>
    rows.map fun r => r.2.map fun z =>
      (z.1.lines.map Line.action, z.2.map fun u => (u.1, u.2.map Detail.Report.obstacles))

def sixteen := answered (0, 16, 27) (0, 16, 21)
def reduced : Except Fault (List Report) :=
  .ok [((false, false), some (none, [some (0, 0, 43), some (0, 16, 21), some (0, 16, 9)]))]
def halted (k : Key) (why : Problem := .unresolved) : Except Fault (List Report) :=
  .ok [((false, false), some (some (k, .recorded why), [none, none]))]
def line (x y : Claim) := Change.net 33 (serial x.b) (serial y.b) 16

theorem regression :
    ask (two second) (tape second) = .error (.earlyData [45]) ∧
    ask three (tape licensed) trio = .error (.earlyData [45]) ∧
    showAt (two second) (tape second) (t := ⟨5, 1⟩) = no ∧
    showAt (two second) (tape second) = sixteen ∧
    showAt three (tape licensed) {} trio = reduced ∧
    history (two second) (tape second) =
      .ok [some ([.stop 32, line left5 right5], [(45, some [.activeNotDue]), (46, some [])])] ∧
    history three (tape licensed) =
      .ok [some ([.stop 32, line third6 right5], [(45, some [.activeNotDue]), (46, some [])])] := by
  repeat' first | apply And.intro | rfl

def duplicate := [received first 45 1, received first 46 2]
def paid := [received first 45 1, sent left5.b 30 49 2, received second 46 3 133]
def sentAt (f : Hearing.File) (t : Moment) : Hearing.File :=
  {f with d := {f.d with notice := {f.d.notice with time := t}}}
def onTime (f : Hearing.File) := sentAt f ⟨5, 2⟩
def simultaneous := two (onTime second) (sentAt first ⟨5, 1⟩)

theorem sequence :
    showAt (two second) duplicate = no ∧
    history (two second) duplicate =
      .ok [some ([.stop 32, .duplicate], [(45, some [.activeNotDue]), (46, none)])] ∧
    showAt (two second) paid (t := ⟨5, 3⟩) = answered (30, 13, 0) (0, 13, 24) ∧
    showAt (two second) (tape second).reverse = .error .order ∧
    showAt (two second) (tape second) {volume := .entire} = Trial.full ∧
    showAt (two second) (tape second) {volume := .partialOpen} = halted 46 := by
  repeat' first | apply And.intro | rfl

theorem dates :
    showAt simultaneous (tape second) dispatch = sixteen ∧
    showAt simultaneous (tape second) = sixteen ∧
    showAt (two second) (tape second) dispatch = no ∧
    showAt three (tape licensed) dispatch trio = .error (.earlyData [46]) ∧
    showAt (two (onTime second)) (tape (onTime second)) dispatch = sixteen ∧
    showAt {two (onTime licensed) with entries := three.entries} (tape (onTime licensed))
      dispatch trio = reduced ∧
    showAt (two second) (tape second) waitRule = halted 45 ∧
    showAt (two second) (tape second) {law := {waitRule.law with checkAt := .sent}} =
      .error (.earlyData [45, 46]) := by
  repeat' first | apply And.intro | rfl

def rightByLaw := {right5 with permittedEarly := true}
def reversedLaw := act rightByLaw left5 16 33
def swapped := {two reversedLaw with entries := [entry left5, entry rightByLaw]}
def differentGrant (g : Bond × Term) :=
  {three with entries := (two licensed).entries ++ [{entry third6 with statute := some g}]}

theorem roles :
    showAt (two reverse) (tape reverse) = sixteen ∧
    history (two reverse) (tape reverse) =
      .ok [some ([.stop 32, line right5 left5], [(45, some [.activeNotDue]), (46, some [])])] ∧
    showAt swapped (tape reversedLaw) = sixteen ∧
    showAt swapped (tape reversedLaw) dispatch = .error (.earlyData [46]) ∧
    showAt swapped (tape reversedLaw) {law := {mature := .symmetric}} = sixteen ∧
    showAt (differentGrant ({third6.b with deal := 201}, third6.term)) (tape licensed) {} trio =
      .error (.hearing (.statements [(46, .active)])) ∧
    showAt (differentGrant (third6.b, after)) (tape licensed) {} trio =
      .error (.hearing (.statements [(46, .active)])) := by
  repeat' first | apply And.intro | rfl

def testOne (f : Hearing.File) (s : Source) (p : Policy := {}) :=
  showAt s [received f 45 1] p
def missing (f : Hearing.File) := testOne f (papersFor f)
def known (f : Hearing.File) := testOne f (source f f)
def need := Except.error (ε := Fault) (α := List Report) (.earlyData [45])
def eleven := answered (0, 11, 32) (0, 11, 26)
def ripe := act a right5 11
def special := act {left5 with permittedEarly := true} right5 11
def oneCase (t : Term) := act {left5 with term := t} right5 11




theorem indispensable :
    missing ripe = need ∧ missing (oneCase same) = need ∧
    missing (oneCase .missing) = need ∧ missing (oneCase .demand) = need ∧
    missing special = need ∧ missing first = no ∧
    Mandate.expected special = Mandate.expected (toggle special true) ∧
    known special = no ∧ known (toggle special true) = eleven ∧
    known ripe = no ∧ known (toggle ripe true) = eleven ∧
    known first = no ∧ known (toggle first true) = no ∧
    testOne (oneCase same) (papersFor (oneCase same)) dispatch = no := by
  repeat' first | apply And.intro | rfl

def unknownBook := {two second with bar := {agreement := .unknown, onClaim := some (201, 7)}}
def unknownAct (x : Evidence) := two second {first with availableRight := x}

theorem unknown :
    missing {ripe with availableRight := .unknown} = need ∧
    known (toggle {ripe with availableRight := .unknown} true) = halted 45 ∧
    showAt (unknownAct .unknown) (tape second) = sixteen ∧
    showAt (unknownAct .conflict) (tape second) = halted 45 ∧
    showAt unknownBook (tape second) =
      .ok [((false, false), some (none, [some (0, 16, 27), some (0, 16, 21)])),
           ((false, true), some (none, [some (0, 0, 43), some (0, 0, 37)]))] ∧
    showAt {two second with bar := {agreement := .conflict}} (tape second) =
      .error (.hearing .assumptions) := by
  repeat' first | apply And.intro | rfl

def bothSettings := several first second
def falseMark := {first with canPrepay := true}
def counterfeit : Source :=
  {two second with sheets := fun k => if k = 132 then some (Mandate.expected second)
                                     else (two second).sheets k}
def from99 := fromOther left5
def many := [received first 45 1, received licensed 46 2 133, received licensed 47 3 133]

theorem safeguards :
    missing (toggle first true) = need ∧ missing falseMark = need ∧
    known falseMark = .error (.hearing (.statements [(45, .mismatch)])) ∧
    testOne first {papersFor first with entries := [lot left5 true, entry right5]} =
      .error (.hearing (.statements [(45, .active)])) ∧
    testOne special (papersFor special false) = need ∧
    testOne special {source special special with entries := [lot left5, lot right5]} =
      .error (.hearing (.statements [(45, .active)])) ∧
    showAt counterfeit (tape second) = .error (.paper [(45, .wrongText 132)]) ∧
    showAt {two second with entries := [entry a, entry right5]} (tape second) =
      halted 45 (.title (serial a.b)) ∧
    showAt {two second with entries := [entry left5, entry right5, entry left5]} (tape second) =
      .error .duplicateName ∧
    showAt (two second from99) (tape second) = sixteen ∧
    showAt (two second) [mistake first, received second 46 2 133] = sixteen ∧
    showAt three many dispatch trio ⟨5, 3⟩ = .error (.earlyData [46, 47]) := by
  repeat' first | apply And.intro | rfl

theorem completeData :
    review bothSettings {} .either (tape second) ⟨5, 2⟩ =
      Catalog.review bothSettings {} .either (tape second) ⟨5, 2⟩ ∧
    showAt bothSettings (tape second) = sixteen ∧
    history bothSettings (tape second) =
      .ok [some ([.stop 32, line left5 right5],
        [(45, some [.activeNotDue, .passiveNotDue]), (46, some [])])] ∧
    showAt (papersFor (thirteen late)) [received (thirteen late) 45 1,
        received (thirteen late) 46 2] = need ∧
    showAt (papersFor (thirteen a)) [received (thirteen a) 45 1,
        received (thirteen a) 46 2] = need := by
  repeat' first | apply And.intro | rfl




def later := act left5 {right5 with term := .on ⟨5, 3⟩} 11

theorem limit :
    showAt (papersFor later) duplicate = .error (.earlyData [46]) ∧
    showAt (papersFor later) [received later 46 2] = .error (.earlyData [46]) ∧
    history (source later later) duplicate =
      .ok [some ([.stop 32, .duplicate], [(45, some [.activeNotDue, .passiveNotDue]), (46, none)])] ∧
    showAt (source (toggle later true) (toggle later true)) duplicate = no ∧
    showAt (source (toggle later true) (toggle later true)) [received later 46 2] = eleven := by
  repeat' first | apply And.intro | rfl

end Dogma.Offset.Register.Audit.Catalog.Maturity.Tests
