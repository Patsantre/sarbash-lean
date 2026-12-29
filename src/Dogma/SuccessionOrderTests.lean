import Dogma.SuccessionOrderDemand
import Dogma.ContinuationThingBoundary

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 16000
namespace Dogma.SuccessionOrder.Tests
open Personal Personal.Promise Personal.Transfer.Inheritance.File
open Personal.Transfer.Collateral.Damage Current ContinuationThing
open ContinuationThing.Tests
open Obligations.Surety (Route)

def heir5 : Data :=
  let e := Trial.heirs
  {e with
    death := {e.death with happened := ⟨5,1⟩},
    accepted := {e.accepted with date := ⟨5,2⟩, known := ⟨5,3⟩}, known := ⟨6,0⟩}

def merge5 : Company.Record :=
  {Company.Check.union with
    occurred := ⟨5,1⟩, registration := .decided true ⟨5,3⟩, known := ⟨6,0⟩}
def keep5 := {merge5 with form := .conversion}
def issued5 := {late with time := ⟨5,2⟩}

def at5 (h : History) : History :=
  let f := h.i.file.payment
  let t : Moment := ⟨7,1⟩
  let pay := {f.paid with delivery := {f.paid.delivery with time := t}}
  let g := {f with move := {f.move with date := t}, paid := pay}
  {h with cut := ⟨5,7⟩,i := {h.i with file := {h.i.file with payment := g,cut := t}}}

def trial5 (ev : Event) (x := issued5) := at5 (pair ev ⟨[],[x]⟩)
def base5 := trial5 (.death heir5)
def sub := withRoute base5 .subsidiary
def merged := withRoute (trial5 (.company merge5)) .subsidiary
def same := withRoute (trial5 (.company keep5) {issued5 with what := {issued5.what with giver := 0}}) .subsidiary
def privateDuty := {heir5 with
    nature := {heir5.nature with debtor := ⟨true,false⟩}, accepted := {heir5.accepted with accepted := false}}
def personal5 := withRoute (at5 (one (.death privateDuty))) .subsidiary

def call (who n : Nat) : Secondary.Call := ⟨201,11,⟨5,3⟩,⟨who,1,7,n,some ⟨5,6⟩⟩⟩
def refusal (who n : Nat) : Secondary.Answer := ⟨202,11,⟨5,4⟩,⟨201,who,1,n,some ⟨5,5⟩⟩⟩
def sheet (n : Nat) (m : Secondary.Means.Means := ⟨0,0,0⟩) : Secondary.Means.Snapshot :=
  ⟨201,⟨5,7⟩,n,m⟩
def asked (n := 6) (who := 4) : Paper :=
  ⟨.money 1,⟨call who n,some (refusal who n)⟩,some (sheet n)⟩

def readBoth := Routes.Check.together .uncovered
def seek (h : History) (p : Paper := asked) (n := 5) :=
  present h (proven 6) (some p) readBoth n

def cash (n : Nat) := some (Suit.mk 1 2 100 7 (.money 1) n)
def oneThing := some (Suit.mk 1 2 100 7 (.thing 42) 1)
def balance5 (p : Party) (q := 1) : Account := ⟨article 2,p,100,2,.ordinary,2,q⟩
def carried := balance5 (heir heir5)


theorem replay :
    status (deliveredAt 5) = some (.solidary,.live (balance5 (heir Trial.heirs))) ∧
    potential (deliveredAt 5) atPrice = some .unknown ∧
    potential (deliveredAt 5) (proven 0) = some (.known none) ∧
    potential (deliveredAt 5) (proven 4) = money 4 ∧
    potential (deliveredAt 5) (proven 6) = money 5 ∧
    potential (material (deliveredAt 5)) (proven 6) = goods 1 ∧
    status (deliveredAt 4) = none ∧
    status (withRoute (deliveredAt 5) .subsidiary) =
      some (.subsidiary,.live (balance5 (heir Trial.heirs))) := by
  repeat' first | apply And.intro | rfl


theorem fork :
    review base5 = some carried ∧ review sub = none ∧
    status base5 = some (.solidary,.live carried) ∧
    status sub = some (.subsidiary,.live carried) ∧
    sub.deed.debtor = 0 ∧ sub.deed.route = .subsidiary ∧ carried.current.debtor = 4 ∧
    carried.current.object = .thing 42 ∧ carried.current.units = 1 ∧
    potential sub (proven 6) = money 5 ∧
    present base5 (proven 6) none readBoth 5 = cash 5 ∧
    present sub (proven 6) none readBoth 5 = none ∧
    seek sub = cash 5 ∧ seek sub asked 6 = none ∧
    status (withRoute sub .agreedOrder) = some (.agreedOrder,.live carried) ∧
    seek (withRoute sub .agreedOrder) = none := by
  repeat' first | apply And.intro | rfl

theorem breachAndValue :
    status (withoutDefault sub) = some (.subsidiary,.live carried) ∧
    potential (withoutDefault sub) (proven 6) = some (.known none) ∧
    seek (withoutDefault sub) = none ∧
    potential sub atPrice = some .unknown ∧
    present sub atPrice (some asked) readBoth 1 = none ∧
    potential sub (proven 0) = some (.known none) ∧
    potential sub (proven 4) = money 4 ∧
    present sub (proven 4) (some (asked 4)) readBoth 4 = cash 4 ∧
    present sub (proven 4) (some (asked 4)) readBoth 5 = none := by
  repeat' first | apply And.intro | rfl

def noReply (endAt : Moment) :=
  let a := call 4 6
  {asked with dialog := ⟨{a with what := {a.what with deadline := some endAt}},none⟩}
def changed (a : Secondary.Answer) :=
  {asked with dialog := ⟨call 4 6,some a⟩}

theorem receipt :
    seek sub (noReply ⟨5,7⟩) = none ∧ seek sub (noReply ⟨5,6⟩) = cash 5 ∧
    seek sub (changed (refusal 4 0)) = none ∧
    seek sub (changed (refusal 4 4)) = none ∧
    seek sub (changed (refusal 4 4)) 4 = cash 4 ∧
    seek sub (changed (refusal 9 6)) = none ∧
    seek sub (changed {refusal 4 6 with uid := 91}) = none ∧
    seek sub (changed {refusal 4 6 with what := {(refusal 4 6).what with toId := 202}}) = none ∧
    seek sub {asked with dialog := ⟨{call 4 6 with time := ⟨5,2⟩},some (refusal 4 6)⟩} = none ∧
    seek sub {asked with asset := .thing 42} = none := by
  repeat' first | apply And.intro | rfl

def direct (m : Secondary.Means.Means) := {asked with ways := some (sheet 6 m)}
def full := direct ⟨6,0,0⟩
def part := direct ⟨2,0,0⟩

theorem limits :
    present sub (proven 6) (some full) .firstOnly 5 = cash 5 ∧
    seek sub full 1 = none ∧ seek sub (direct ⟨0,6,0⟩) 1 = none ∧
    seek sub part 5 = none ∧ seek sub part 4 = cash 4 ∧
    present sub (proven 6) (some part) (.together .complete) 5 = cash 5 ∧
    present sub (proven 6) (some part) (.together .exhaust) 1 = none ∧
    seek sub (direct ⟨2,2,2⟩) 4 = cash 4 ∧
    seek sub (direct ⟨2,2,3⟩) 4 = none ∧
    seek sub {asked with ways := none} = none ∧
    seek sub {asked with ways := some {sheet 6 with asOf := ⟨5,6⟩}} = none ∧
    seek sub {asked with ways := some {sheet 6 with requestId := 203}} = none ∧
    seek sub {asked with ways := some (sheet 5)} = none ∧
    seek base5 full = cash 5 := by
  repeat' first | apply And.intro | rfl

def inKind := {asked 1 with asset := .thing 42}
theorem natural :
    potential (material sub) atPrice = goods 1 ∧
    present (material sub) atPrice none readBoth 1 = none ∧
    present (material sub) atPrice (some inKind) readBoth 1 = oneThing ∧
    present (material sub) atPrice (some inKind) readBoth 2 = none ∧
    present (material sub) atPrice (some (asked 1)) readBoth 1 = none ∧
    present (material sub) atPrice
      (some {inKind with ways := some (sheet 1 ⟨0,1,0⟩)}) readBoth 1 = none ∧
    status (material sub ⟨.no,.yes⟩) = none ∧
    status (material sub ⟨.yes,.unknown⟩) = none := by
  repeat' first | apply And.intro | rfl

def complete5 := {sub with xs := ⟨[],[{issued5 with what := {issued5.what with units := 2}}]⟩}
def single5 := withRoute (at5 {one (.death heir5) with xs := ⟨[],[issued5]⟩}) .subsidiary

theorem extinction :
    status complete5 = some (.subsidiary,.performed (balance5 (heir heir5) 0)) ∧
    status single5 = some (.subsidiary,.performed ⟨article 1,heir heir5,100,2,.ordinary,1,0⟩) ∧
    potential complete5 (proven 6) = none ∧ seek complete5 = none ∧
    status personal5 = some (.subsidiary,.personal ⟨7,100,⟨5,1⟩,1⟩) ∧
    locate personal5 = none ∧ retained personal5 = none ∧ seek personal5 = none ∧
    status {personal5 with event := .death {privateDuty with nature :=
      {privateDuty.nature with debtor := ⟨false,true⟩}}} =
      some (.subsidiary,.personal ⟨7,100,⟨5,1⟩,1⟩) ∧
    status {personal5 with event := .death {privateDuty with nature := heir5.nature}} = none ∧
    status {personal5 with event := .death heir5} =
      some (.subsidiary,.live ⟨article 1,heir heir5,100,2,.ordinary,1,1⟩) ∧
    status {personal5 with cut := ⟨5,0⟩} = none ∧
    status {personal5 with cut := ⟨5,1⟩} = some (.subsidiary,.personal ⟨7,100,⟨5,1⟩,1⟩) := by
  repeat' first | apply And.intro | rfl

theorem corporations :
    status merged = some (.subsidiary,.live (balance5 (Company.atChange merge5 4))) ∧
    status (withRoute merged .solidary) = some (.solidary,.live (balance5 (Company.atChange merge5 4))) ∧
    status same = some (.subsidiary,.live (balance5 (Company.atChange keep5 0))) ∧
    status {merged with event := .company keep5} = none ∧
    present merged (proven 6) none readBoth 5 = none ∧
    seek merged = cash 5 ∧ seek merged (asked 6 0) = none ∧
    seek same = none ∧ seek same (asked 6 0) = cash 5 ∧
    seek (withRoute merged .solidary) (asked 6 0) = cash 5 ∧
    status {merged with event := .company {merge5 with registration := .pending}} = none ∧
    status {merged with event := .company {merge5 with allocation := .single 9}} = none := by
  repeat' first | apply And.intro | rfl

def another := {heir5 with accepted := {heir5.accepted with heir := 9}}
def foreign5 := {sub with event := .death another}
def changeAct (x : Item Delivery) := {sub with xs := ⟨[],[x]⟩}

theorem attemptedRefutation :
    locate foreign5 = some (heir another) ∧ status foreign5 = none ∧
    status {sub with event := .death {heir5 with accepted := {heir5.accepted with estate := 81}}} = none ∧
    status {personal5 with event := .death {privateDuty with death := {privateDuty.death with who := 9}}} = none ∧
    status (changeAct {issued5 with time := ⟨5,1⟩}) = none ∧
    status (changeAct {issued5 with what := {issued5.what with giver := 9}}) = none ∧
    status (changeAct {issued5 with what := {issued5.what with giver := 0}}) = none ∧
    status (changeAct {issued5 with what := {issued5.what with object := .thing 43}}) = none ∧
    status (changeAct {issued5 with what := {issued5.what with units := 3}}) = none ∧
    status {sub with subject := {article 2 with source := 28}} = none ∧
    status {sub with measure := .individual} = none ∧
    status {sub with i := recipient sub.i (heir heir5)} = none ∧
    seek sub (asked 6 9) = none ∧ seek sub (asked 6 0) = none ∧
    seek foreign5 (asked 6 9) = none := by
  repeat' first | apply And.intro | rfl



theorem personalPosition :
    status (withoutDefault personal5) = some (.subsidiary,.personal ⟨7,100,⟨5,1⟩,1⟩) ∧
    status {sub with event := .death {privateDuty with accepted := heir5.accepted}} =
      some (.subsidiary,.personal ⟨7,100,⟨5,1⟩,2⟩) ∧
    status {sub with xs := ⟨[{early with time := ⟨5,0⟩}],[issued5]⟩} =
      some (.subsidiary,.performed ⟨article 2,heir heir5,100,2,.ordinary,1,0⟩) ∧
    status {sub with xs := ⟨[{early with time := ⟨5,1⟩}],[issued5]⟩} = none ∧
    status {sub with event := .death {heir5 with accepted :=
      {heir5.accepted with date := ⟨5,3⟩}}} = none := by
  repeat' first | apply And.intro | rfl

theorem combined :
    evaluate sub (proven 6) none .uncovered 5 =
      ⟨.subsidiary,some (.live carried),money 5,none,none⟩ ∧
    evaluate sub (proven 6) (some asked) .uncovered 5 =
      ⟨.subsidiary,some (.live carried),money 5,cash 5,cash 5⟩ ∧
    evaluate sub (proven 6) (some full) .uncovered 5 =
      ⟨.subsidiary,some (.live carried),money 5,cash 5,none⟩ ∧
    evaluate complete5 (proven 6) (some asked) .uncovered 5 =
      ⟨.subsidiary,some (.performed (balance5 (heir heir5) 0)),none,none,none⟩ ∧
    evaluate personal5 (proven 6) (some asked) .uncovered 5 =
      ⟨.subsidiary,some (.personal ⟨7,100,⟨5,1⟩,1⟩),none,none,none⟩ ∧
    evaluate foreign5 (proven 6) (some asked) .uncovered 5 =
      ⟨.subsidiary,none,none,none,none⟩ := by
  repeat' first | apply And.intro | rfl



theorem witness5 :
    Record sub (heir heir5) ∧ Balance sub (heir heir5) 2 1 ∧
    Mortal.Accepted heir5.death heir5.accepted sub.cut heir5.known ∧
    inspect sub = some carried ∧
    Permissible sub (proven 6) (some asked) readBoth 5 ⟨1,2,100,7,.money 1,5⟩ := by
  have f : Record sub (heir heir5) := (recorded_iff ..).mp rfl
  have b : Balance sub (heir heir5) 2 1 :=
    (ContinuationThing.balance_iff ..).mpr ⟨by decide,rfl,rfl⟩
  have a : Mortal.Accepted heir5.death heir5.accepted sub.cut heir5.known :=
    (Mortal.authorized ..).mp rfl
  have ok : inspect sub = some carried :=
    (SuccessionOrder.death_iff (h:=sub) (e:=heir5) rfl f b (by decide)).mpr ⟨rfl,rfl,rfl,rfl,a⟩
  exact ⟨f,b,a,ok,(present_iff ..).mp rfl⟩

theorem witnessMerger :
    Record merged (Company.atChange merge5 4) ∧ Company.One merged.i merge5 merged.cut 4 ∧
    inspect merged = some (balance5 (Company.atChange merge5 4)) := by
  have f : Record merged (Company.atChange merge5 4) := (recorded_iff ..).mp rfl
  have b : Balance merged (Company.atChange merge5 4) 2 1 :=
    (ContinuationThing.balance_iff ..).mpr ⟨by decide,rfl,rfl⟩
  have a : Company.One merged.i merge5 merged.cut 4 := (Company.exactParty ..).mp rfl
  exact ⟨f,a,(SuccessionOrder.company_iff (h:=merged) (x:=merge5) rfl f b).mpr
    ⟨a,rfl,by intro bad; contradiction,rfl,rfl⟩⟩

end Dogma.SuccessionOrder.Tests
