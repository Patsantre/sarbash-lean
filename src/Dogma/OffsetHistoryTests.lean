import Dogma.OffsetHistoryProof
import Dogma.OffsetMatureTests

set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 46000

namespace Dogma.Offset.Register.Audit.Catalog.History.Tests
open Trial

def left := Maturity.Tests.left5
def right (pos : Nat) := {b with term := .on ⟨5,pos⟩}
def letter (pos : Nat) := act left (right pos) 11 32
def nextAct (pos : Nat) := act left (right pos) 16 33
def stage (j : Nat) : Moment := ⟨5,j⟩
def cutOff := stage 3
def names := Maturity.Tests.pair
def first := received (letter 3) 45 1
def repeat32 := received (letter 3) 46 2
def new33 := received (nextAct 3) 47 3 133
def tape := [first, repeat32, new33]



def file (pos : Nat) (answer : Option Bool := none) :=
  let x := answer.getD false
  let s := several (toggle (letter pos) x) (toggle (nextAct pos) x)
  {s with entries := [Maturity.Tests.entry left,
    match answer with
    | none => Maturity.Tests.entry (right pos)
    | some t => lot (right pos) false t]}

def result (s : Source) (es := tape) (p : Policy := {}) (v := Veto.Social.either)
    (d := cutOff) := balances s p v es d names
def logOf (s : Source) (es := tape) (p : Policy := {}) (v := Veto.Social.either)
    (d := cutOff) :=
  (review s p v es d).map fun rows =>
    rows.map fun r => (r.1, r.2.map fun z =>
      (z.1.lines.map Line.action, z.2.map fun h => (h.1,h.2.map Detail.Report.obstacles)))
def need (is : List Key) : Except Fault (List Report) := .error (.earlyData is)
def sixteen := Maturity.Tests.sixteen
def both := answered (0,27,16) (0,27,10)
def net33 := Change.net 33 (serial a.b) (serial b.b) 16
def net32 := Change.net 32 (serial a.b) (serial b.b) 11

theorem regression :
    letter 3 = Maturity.Tests.later ∧
    Maturity.balances (file 3) {} .either tape cutOff names = need [46] ∧
    Catalog.balances (file 3) {} .either tape cutOff names = need [45,46] ∧
    result (file 3) (d := stage 0) = no ∧
    result (file 3) (d := stage 1) = no ∧
    result (file 3) (d := stage 2) = no ∧
    result (file 3) = sixteen ∧
    logOf (file 3) = .ok [((false,false),some
      ([.stop 32,.duplicate,net33],[(45,some [.activeNotDue]),(46,none),(47,some [])]))] := by
  repeat' first | apply And.intro | rfl

theorem answers :
    result (file 3 (some false)) = sixteen ∧
    result (file 3 (some true)) = sixteen ∧
    (file 3 (some false)).sheets 132 = (file 3 (some true)).sheets 132 ∧
    (file 3 (some false)).sheets 133 = (file 3 (some true)).sheets 133 ∧
    result (file 3) [repeat32,new33] = need [46] ∧
    result (file 3 (some false)) [repeat32,new33] = sixteen ∧
    result (file 3 (some true)) [repeat32,new33] = both ∧
    result (file 3) [mistake (letter 3),repeat32,new33] = need [46] ∧
    result (file 3 (some true)) [mistake (letter 3),repeat32,new33] = both ∧
    logOf (file 3 (some true)) [mistake (letter 3),repeat32,new33] =
      .ok [((false,false),some ([.ignored,net32,net33],[(45,none),(46,some []),(47,some [])]))] := by
  repeat' first | apply And.intro | rfl

theorem later :
    Maturity.balances (file 4) {} .either tape cutOff names = need [46,47] ∧
    result (file 4) = need [47] ∧
    result (file 4) (d := stage 2) = no ∧
    result (file 4 (some false)) = no ∧ result (file 4 (some true)) = sixteen ∧
    result (file 4) [repeat32,new33] = need [46,47] ∧
    result (file 4) [repeat32,{repeat32 with uid := 47, time := cutOff}] = need [46] ∧
    result (file 4) [first,repeat32,{new33 with time := stage 4}] (d := stage 4) = sixteen ∧
    result (file 4) tape (d := stage 4) = need [47] := by
  repeat' first | apply And.intro | rfl

def onDispatch (pos j : Nat) : Source :=
  let g := Maturity.Tests.sentAt (nextAct pos) (stage j)
  {several (letter pos) g with entries := (file pos).entries}

theorem dates :
    result (file 3) tape dispatch = no ∧
    result (file 4) tape dispatch = no ∧
    result (file 4 (some true)) tape dispatch = no ∧
    result (onDispatch 3 2) tape dispatch = need [47] ∧
    result (onDispatch 3 2) tape {} = sixteen ∧
    result (onDispatch 3 3) tape dispatch = sixteen ∧
    result (onDispatch 3 3) tape dispatch (d := stage 2) = no ∧
    result (onDispatch 3 4) tape dispatch = Maturity.Tests.halted 47 (.chronology 133) ∧
    result (file 3) tape waitRule = need [45,46] := by
  repeat' first | apply And.intro | rfl



def turn (grant : Bool) :=
  act {(right 4) with permittedEarly := grant} left 16 33
def swapped (grant : Bool) :=
  {several (letter 4) (turn grant) with
    entries := [Maturity.Tests.entry left,Maturity.Tests.entry (turn grant).d.active]}
def revTape := [first,repeat32,received (turn true) 47 3 133]
def wrongGrant (q : Bond × Term) :=
  {swapped true with entries := [Maturity.Tests.entry left,
    {Maturity.Tests.entry (right 4) with statute := some q}]}

theorem activeLaw :
    result (swapped false) revTape = no ∧ result (swapped true) revTape = sixteen ∧
    result (swapped true) revTape dispatch = need [47] ∧
    result (swapped false) revTape dispatch = no ∧
    result (wrongGrant (a.b,(right 4).term)) revTape =
      .error (.hearing (.statements [(47,.active)])) ∧
    result (wrongGrant (b.b,(right 3).term)) revTape =
      .error (.hearing (.statements [(47,.active)])) ∧
    logOf (swapped true) revTape = .ok [((false,false),some
      ([.stop 32,.duplicate,.net 33 (serial b.b) (serial a.b) 16],
       [(45,some [.activeNotDue]),(46,none),(47,some [])]))] := by
  repeat' first | apply And.intro | rfl


def further (f : Hearing.File) : Source :=
  {several (letter 3) f with entries := (file 3).entries}
def confirmation := received (letter 3) 46 2 133
def revision := act left (right 3) 12 32
def newText := act left (right 3) 11 33
def otherPaper := received (letter 3) 47 3 133
def alienCopy : Event := {repeat32 with what := Row.delivery 144 2}

theorem identity :
    result (further (letter 3)) [first,confirmation] = no ∧
    logOf (further (letter 3)) [first,confirmation] =
      .ok [((false,false),some ([.stop 32,.duplicate],[(45,some [.activeNotDue]),(46,none)]))] ∧
    result (further revision) [first,confirmation] = .error (.paper [(46,.wrongText 133)]) ∧
    result (further (letter 4)) [first,confirmation] = .error (.paper [(46,.wrongText 133)]) ∧
    result (further (Maturity.Tests.sentAt (letter 3) (stage 1))) [first,confirmation] =
      .error (.paper [(46,.wrongTime 133)]) ∧
    result (file 3) [first,alienCopy,new33] = .error (.paper [(46,.absent 144)]) ∧
    (letter 3).d.notice.what = newText.d.notice.what ∧
    result (further newText) [first,confirmation] = need [46] ∧
    result (further newText) [first,otherPaper] = Maturity.Tests.eleven ∧
    result (further (letter 3)) [first,otherPaper] = no := by
  repeat' first | apply And.intro | rfl

def matureFirst := received (letter 3) 31 3
def matureCopy := received (letter 3) 32 4 133
def secondEleven := answered (0,22,21) (0,22,15)
def doubled (f : Hearing.File) := result (further f) [matureFirst,matureCopy] (d := stage 4)
def relayed := [first, {repeat32 with time := stage 3}, {new33 with time := stage 4}]

theorem separate :
    doubled (letter 3) = Maturity.Tests.eleven ∧ doubled newText = secondEleven ∧
    result (file 3) relayed (d := stage 4) = sixteen ∧
    result (file 3) (first :: {repeat32 with uid := first.uid} :: [new33]) = .error .order ∧
    result (file 3) [first,{repeat32 with time := first.time},new33] = .error .order ∧
    result (file 3) [repeat32,first,new33] = .error .order ∧
    result (file 3) [first,{repeat32 with deal := 999},new33] = Maturity.Tests.halted 46 (.altered 132) ∧
    result (file 3) [first,{repeat32 with what := .delivery 132 99},new33] = sixteen ∧
    result (file 3) [first,repeat32,new33,{alienCopy with uid := 48, time := stage 4}] = sixteen ∧
    result (file 3) [first,repeat32,new33,{alienCopy with uid := 48, time := stage 4}] (d := stage 4) =
      .error (.paper [(48,.absent 144)]) := by
  repeat' first | apply And.intro | rfl

def validCash := sent a.b 30 32 0
def stranger := sent c.b 6 32 0
def extra := {file 3 with entries := (file 3).entries ++ [lot c]}
def mixed := [first,sent a.b 30 34 2,{repeat32 with time := stage 3},{new33 with time := stage 4}]

theorem cash :
    result (file 3) (validCash :: tape) = answered (30,13,0) (0,13,24) ∧
    result (file 3) mixed (d := stage 4) = answered (30,13,0) (0,13,24) ∧
    result extra (stranger :: tape) = sixteen ∧
    balances extra {} .either (stranger :: tape) cutOff (names ++ [id c.b]) =
      .ok [((false,false),some (none,[some (0,16,27),some (0,16,21),some (6,0,19)]))] ∧
    result extra [stranger,repeat32,new33] = need [46] ∧
    result (file 3) [validCash,repeat32,new33] = need [46] ∧
    result (file 3) [stranger,repeat32,new33] = refused 32 (203,7) ∧
    result (file 3) tape {volume := .entire} = Trial.full ∧
    result (file 3) tape {volume := .partialOpen} = Maturity.Tests.halted 47 := by
  repeat' first | apply And.intro | rfl

def lawStop : Except Fault (List Report) :=
  .ok [((true,false),some (none,[some (0,0,43),some (0,0,37)]))]
def pact (u : Bar) (pos := 4) := {file pos with bar := u}
def kind (k : Veto.Kind) (active := false) :=
  {file 4 with entries :=
    [{Maturity.Tests.entry left with kind := if active then k else .other},
     {Maturity.Tests.entry (right 4) with kind := if active then .other else k}]}

theorem prohibitions :
    result (pact {statute := .yes}) = lawStop ∧
    result (pact {agreement := .yes,byParty := some 1,onClaim := some (202,7),above := 15}) =
      blocked ∧
    result (pact {agreement := .yes,onClaim := some (201,7)}) = blocked ∧
    result (pact {agreement := .yes,onClaim := some (203,7)}) = need [47] ∧
    result (pact {agreement := .yes,byParty := some 2}) = need [47] ∧
    result (pact {agreement := .yes,above := 16}) = need [47] ∧
    result (kind .life) = no ∧ result (kind .health) = no ∧
    result (kind .alimony) = no ∧ result (kind .support) = no ∧
    result (kind .life true) = no ∧ result (kind .health true) = no ∧
    result (kind .alimony true) = no ∧ result (kind .support true) = no ∧
    result (kind .support) tape {} .recipient = no ∧
    result (kind .support true) tape {} .recipient = need [47] ∧
    logOf (pact {agreement := .yes,above := 15}) =
      .ok [((false,true),some ([.stop 32,.duplicate,.stop 33],
        [(45,some [.activeNotDue]),(46,none),(47,some [.veto])]))] := by
  repeat' first | apply And.intro | rfl

def withClaims (x y : Claim) :=
  {several (act x y 11) (act x y 16 33) with
    entries := [Maturity.Tests.entry x, Maturity.Tests.entry y]}
def limited (active : Bool) (j := 2) :=
  if active then withClaims {left with expiry := some (stage j)} (right 4)
  else withClaims left {(right 4) with expiry := some (stage j)}
def listedLaw : Policy := {law := {view := {expiry := .both}}}
def bars (a b : List Stop) := withClaims {left with bars := a} {(right 4) with bars := b}
def withAct (f : Hearing.File) := {several (letter 4) f with entries := (file 4).entries}
def atSend (f : Hearing.File) := withAct (Maturity.Tests.sentAt f (stage 2))

theorem titles :
    result (limited true) = no ∧ result (limited true 3) = need [47] ∧
    result (limited false) = need [47] ∧ result (limited false) tape listedLaw = no ∧
    result (bars [.lifeHealth] []) = no ∧ result (bars [] [.lifelongSupport]) = no ∧
    result (bars [.alimony] []) = no ∧ result (bars [] [.statute]) = no ∧
    result (bars [.agreement] []) = no ∧
    result (withAct {nextAct 4 with prohibited := true}) = no ∧
    result (withAct {nextAct 4 with reasonable := true}) = need [47] ∧
    result (withAct {nextAct 4 with reasonable := true}) tape
      {law := {objection := .justifiedBelief}} = no ∧
    result (atSend (nextAct 4)) tape dispatch = need [47] ∧
    result (atSend {nextAct 4 with prohibited := true}) tape dispatch = no ∧
    result {atSend (nextAct 4) with bar := {agreement := .yes}} tape dispatch = blocked ∧
    logOf (bars [.lifeHealth,.agreement] [.alimony]) = .ok [((false,false),some
      ([.stop 32,.duplicate,.stop 33],[(45,some [.activeNotDue,.activeBar,.passiveBar]),
        (46,none),(47,some [.activeBar,.passiveBar])]))] := by
  repeat' first | apply And.intro | rfl

def uncertain := pact {statute := .unknown,agreement := .unknown}
def neither := (false,false)
def badFirst := {letter 4 with availableRight := Evidence.conflict}
def noPrefix := {several badFirst (nextAct 4) with entries := (file 4).entries}

theorem alternatives :
    worlds uncertain = [(false,false),(false,true),(true,false),(true,true)] ∧
    possible uncertain {} .either neither tape new33 ⟨33,(nextAct 4).d.notice.what⟩
      (nextAct 4) = true ∧
    possible uncertain {} .either (false,true) tape new33 ⟨33,(nextAct 4).d.notice.what⟩
      (nextAct 4) = false ∧
    result uncertain = need [47] ∧ result (pact {statute := .unknown}) = need [47] ∧
    result (pact {agreement := .unknown}) = need [47] ∧
    result (pact {agreement := .unknown} 3) =
      .ok [((false,false),some (none,[some (0,16,27),some (0,16,21)])),
        ((false,true),some (none,[some (0,0,43),some (0,0,37)]))] ∧
    result (pact {statute := .conflict}) = .error (.hearing .assumptions) ∧
    result (pact {agreement := .conflict}) = .error (.hearing .assumptions) ∧
    result (withAct {nextAct 4 with availableRight := .unknown}) = need [47] ∧
    result (withAct {nextAct 4 with availableRight := .no}) = no ∧
    result (withAct {nextAct 4 with availableRight := .conflict}) = Maturity.Tests.halted 47 ∧
    result noPrefix = Maturity.Tests.halted 45 := by
  repeat' first | apply And.intro | rfl



def evidence (bnd : Bond) (rules : List Early.Rule) (claim : Bool) :=
  let setting : Early.Setting := ⟨bnd,true,true,rules,false⟩
  {file 4 (some claim) with entries := [Maturity.Tests.entry left,
    {Maturity.Tests.entry (right 4) with setting := some setting}]}
def yesRule : Early.Rule := ⟨7,.law,true⟩
def noRule : Early.Rule := ⟨7,.terms,false⟩
def repeatedDefect (why : Dates.Defect) : Except Fault (List Report) :=
  .error (.hearing (.statements [(45,why),(46,why),(47,why)]))

theorem evidenceChecks :
    result (evidence b.b [] false) = no ∧
    result (evidence b.b [noRule] false) = no ∧
    result (evidence b.b [yesRule] true) = sixteen ∧
    result (evidence b.b [yesRule,noRule] true) = repeatedDefect .incompatible ∧
    result (evidence b.b [yesRule] false) = repeatedDefect .passive ∧
    result (evidence b.b [⟨8,.law,true⟩] true) = repeatedDefect .passive ∧
    result (evidence a.b [yesRule] true) = repeatedDefect .anotherDebt ∧
    result (withAct (toggle (nextAct 4) true)) = need [47] ∧
    result (withAct {nextAct 4 with canPrepay := true}) = need [47] ∧
    result {file 4 with entries := [Maturity.Tests.entry left,lot (right 4) false true]} =
      repeatedDefect .passive ∧
    result {file 4 with entries := [Maturity.Tests.entry left, Maturity.Tests.entry left]} =
      .error .duplicateName := by
  repeat' first | apply And.intro | rfl

def changeFirst (g : Hearing.File) := {several g (nextAct 4) with entries := (file 4).entries}
def to99 := {letter 4 with d := {(letter 4).d with notice :=
  {(letter 4).d.notice with what := {(letter 4).d.notice.what with toParty := 99}}}}
def withWrongAddress := [mistake (letter 4),{repeat32 with what := Row.delivery 132 99},new33]
def activeNow := act {left with permittedEarly := true} (right 4) 11
def earlyActive := {several activeNow (nextAct 4) with entries :=
  [Maturity.Tests.entry activeNow.d.active, Maturity.Tests.entry (right 4)]}
def oneOnly := [first,repeat32]
def repeatedAtSend := [received activeNow 45 1,received activeNow 46 2,received activeNow 47 3]

theorem challenge :
    result (changeFirst to99) withWrongAddress = need [47] ∧
    result (changeFirst to99) oneOnly = no ∧
    result (file 4) withWrongAddress = need [47] ∧
    result (file 4) [mistake (letter 4),repeat32,new33] = need [46,47] ∧
    result (file 4) [first,repeat32,{new33 with what := .delivery 133 99}] = no ∧
    result earlyActive oneOnly = need [45] ∧
    result earlyActive repeatedAtSend dispatch = need [45] ∧
    result (papersFor activeNow) repeatedAtSend = need [45] ∧
    result (papersFor activeNow false) repeatedAtSend =
      .error (.hearing (.statements [(45,.active),(46,.active),(47,.active)])) ∧
    result (file 4) [first,{repeat32 with uid := 48},new33] = need [47] ∧
    result (file 4) [{first with time := stage 2},{repeat32 with time := stage 3}] =
      need [45] := by
  repeat' first | apply And.intro | rfl




def mixedPrefix : Source :=
  let g := act left (right 4) 16 33
  let third := {b with b := {b.b with deal := 203}, term := Term.missing}
  let h := act left third 11
  {several h g with entries := [Maturity.Tests.entry left,Maturity.Tests.entry (right 4),
    Maturity.Tests.entry third], bar := {agreement := .unknown,onClaim := some (203,7)}}
def forkStart : Event := ⟨45,203,stage 2,.delivery 132 2⟩
def forkTape := [forkStart,new33]
def openVolume : Policy := {volume := .partialOpen}

theorem fork :
    (past mixedPrefix openVolume .either (false,false) forkTape new33).failure =
      some (45,.recorded .unresolved) ∧
    (past mixedPrefix openVolume .either (false,true) forkTape new33).failure = none ∧
    result mixedPrefix forkTape openVolume = need [47] ∧
    result {mixedPrefix with bar := {agreement := .no}} forkTape openVolume =
      Maturity.Tests.halted 45 ∧
    result {mixedPrefix with bar := {agreement := .unknown}} forkTape openVolume =
      .ok [((false,false),some (some (45,.recorded .unresolved),[none,none])),
           ((false,true),some (none,[some (0,0,43),some (0,0,37)]))] := by
  repeat' first | apply And.intro | rfl

end Dogma.Offset.Register.Audit.Catalog.History.Tests
