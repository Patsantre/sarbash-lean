import Dogma.NoticeSurplusTransfer
import Dogma.OriginationNoticeTests



set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Dogma.Personal.Alert.Arrangement.Source.Surplus.Trials
open Transfer.SuretyOutcome
open Papers.Listing.Bundle.Tests (c j prior)
open Against (book called lack paper)
open Source.Tests (later priorDay sent)

def history := {j with previous := [priorDay]}
def heard := Source.Tests.announcedAll
def quiet := {heard with letters := []}
def one := {heard with told := [sent 1 ⟨1,4⟩]}
def both := {one with told := one.told ++ [sent 9 ⟨2,0⟩]}
def separate := View.byDefect .each


def instruction (f : File) (t : Moment) (w := Basis.claim) :=
  (ask c ⟨0,0⟩ [priorDay] .yes {f with stop := t} w separate).map fun b =>
    (b.notified,b.instruction.mustTell.map Defect.id,b.instruction.notTold.map Defect.id)

def snapshot (f : File) (v := separate) (w := Basis.claim) (a := history) :=
  (review c a f w v).map fun y =>
    (y.title.successor.units,y.title.held,y.kept.map Defect.id,y.lost.map Defect.id)

def price (n : Nat) :=
  (ask c ⟨0,0⟩ [priorDay] .yes (resize heard n) .claim separate).map fun b =>
    (b.inclusive,b.instruction.mustTell.map Defect.id)

theorem reproduce :
    (joint c history).map (fun z => (z.successor,z.held)) = some (called,59) ∧
    ceiling c [priorDay] heard = 99 ∧
    announced c j.birth [priorDay] .yes heard = false ∧
    inquiry c j.birth [priorDay] .yes heard .claim separate = none ∧
    reconsider c history quiet .claim separate called = none ∧
    announced c j.birth [priorDay] .yes (resize heard 99) = true ∧
    announced c j.birth [prior] .yes heard = true ∧
    notice .claim (atPayment heard).p heard.stop heard.letters heard.joined = true ∧
    snapshot quiet = some (40,59,[1,9],[]) ∧
    snapshot heard = some (40,59,[],[1,9]) := by
  repeat' first | apply And.intro | rfl

theorem edges :
    price 0 = none ∧ price 99 = some (⟨99,99,0⟩,[1,9]) ∧
    price 100 = some (⟨99,99,1⟩,[1,9]) ∧ price 101 = some (⟨99,99,2⟩,[1,9]) ∧
    price 39 = some (⟨99,39,0⟩,[1,9]) ∧
    snapshot (resize quiet 0) = none ∧ snapshot (resize quiet 39) = none ∧
    snapshot (resize quiet 40) = some (40,59,[1,9],[]) ∧
    snapshot (resize quiet 99) = some (40,59,[1,9],[]) ∧
    snapshot (resize quiet 101) = some (40,59,[1,9],[]) ∧
    snapshot quiet separate .claim j = some (40,59,[1,9],[]) := by
  repeat' first | apply And.intro | rfl

theorem deadlines :
    instruction heard ⟨1,3⟩ = some (false,[],[]) ∧
    instruction heard ⟨1,4⟩ = some (true,[1],[1]) ∧
    instruction heard ⟨2,0⟩ = some (true,[1],[1]) ∧
    instruction heard ⟨2,1⟩ = some (true,[1,9],[1,9]) ∧
    instruction one ⟨1,4⟩ = some (true,[1],[1]) ∧
    instruction one ⟨2,1⟩ = some (true,[1,9],[9]) ∧
    instruction both ⟨2,1⟩ = some (true,[1,9],[]) ∧
    instruction quiet ⟨2,1⟩ = some (false,[],[]) ∧
    instruction {heard with told := [sent 1 ⟨2,1⟩]} ⟨2,1⟩ = some (true,[1,9],[1,9]) := by
  repeat' first | apply And.intro | rfl

def suit := {quiet with letters := (paper 23).letters}
def joined := {quiet with joined := book.joined}
def twoWays := {heard with joined := book.joined}
def note (u : Key) (t : Moment) := {quiet with letters := [⟨u,11,t,⟨2,0,22⟩⟩]}
def sameTime (uid : Key) := {priorDay with time := heard.p.called, uid := uid}

def interval (e : Item Delivery) :=
  (ask c j.birth [e] .yes heard .claim separate).map fun b =>
    (b.prior,b.inclusive,b.instruction.mustTell.map Defect.id)

theorem simultaneous :
    interval (sameTime 21) = some (⟨100,100,0⟩,⟨99,99,1⟩,[1,9]) ∧
    interval (sameTime 24) = interval (sameTime 21) ∧
    interval (sameTime 22) = none ∧
    interval prior = some (⟨100,100,0⟩,⟨100,100,0⟩,[1,9]) ∧
    snapshot quiet separate .claim {history with previous := [sameTime 21]} =
      some (40,59,[1,9],[]) ∧
    snapshot (note 4 ⟨2,1⟩) = some (40,59,[1,9],[]) ∧
    snapshot (note 6 ⟨2,1⟩) = snapshot (note 4 ⟨2,1⟩) ∧
    snapshot (note 6 ⟨2,0⟩) = some (40,59,[],[1,9]) ∧
    snapshot (note 6 ⟨1,1⟩) = some (40,59,[1,9],[]) ∧
    snapshot (note 5 ⟨2,1⟩) = none := by
  repeat' first | apply And.intro | rfl

theorem channels :
    instruction heard ⟨2,1⟩ .lawsuit = some (false,[],[]) ∧
    instruction suit ⟨2,1⟩ .lawsuit = some (true,[1,9],[1,9]) ∧
    instruction joined ⟨2,1⟩ .lawsuit = some (true,[1,9],[1,9]) ∧
    instruction twoWays ⟨1,4⟩ = some (true,[1],[1]) ∧
    instruction twoWays ⟨2,1⟩ = some (true,[1,9],[1,9]) ∧
    snapshot twoWays = some (40,59,[],[1,9]) ∧
    snapshot {twoWays with letters := (note 31 ⟨1,3⟩).letters} = none ∧
    snapshot {one with told := one.told ++ one.told} = some (40,59,[1],[9]) ∧
    snapshot {heard with issues := [lack,later,lack]} = none ∧
    snapshot {heard with issues := [lack,{later with id := 1}]} = none ∧
    snapshot {heard with proof := [⟨81,1,⟨1,1⟩,true,false⟩,⟨81,9,⟨2,0⟩,true,false⟩]} = none := by
  repeat' first | apply And.intro | rfl

def disputed := {both with proof := [⟨81,9,⟨2,0⟩,true,false⟩]}
def exhibit := {both with proof := [⟨81,22,⟨1,4⟩,false,true⟩]}
theorem readings :
    snapshot one = some (40,59,[1],[9]) ∧
    snapshot one (.byDefect .all) = some (40,59,[],[1,9]) ∧
    snapshot one .byRequest = some (40,59,[],[1,9]) ∧
    snapshot both = some (40,59,[1,9],[]) ∧
    snapshot disputed = some (40,59,[1],[9]) ∧
    snapshot disputed .byRequest = some (40,59,[1,9],[]) ∧
    snapshot exhibit = some (40,59,[1,9],[]) ∧
    snapshot exhibit .byRequest = some (40,59,[],[1,9]) ∧
    snapshot {exhibit with sent := [sent 81 ⟨2,0⟩]} .byRequest = some (40,59,[1,9],[]) := by
  repeat' first | apply And.intro | rfl

def change (f : File) (b : Bond) :=
  {f with p := {f.p with obligation := {f.p.obligation with debt := b}}}

theorem anotherClaim :
    instruction (change heard {c.original with key := 8}) ⟨2,1⟩ = none ∧
    instruction (change heard {c.original with creditor := 3}) ⟨2,1⟩ = none ∧
    instruction (change heard {c.original with debtor := 3}) ⟨2,1⟩ = none ∧
    instruction (change heard {c.original with object := .money 2}) ⟨2,1⟩ = none ∧
    snapshot (change quiet {c.original with deal := 12}) = none ∧
    snapshot (change quiet {c.original with units := 99}) = none ∧
    snapshot {quiet with p := {quiet.p with obligation := {quiet.p.obligation with bound := 99}}} = none ∧
    snapshot {quiet with p := {quiet.p with obligation := {quiet.p.obligation with additional := 3}}} = none ∧
    snapshot {quiet with letters := (paper 26).letters} = some (40,59,[1,9],[]) ∧
    snapshot {quiet with letters := [⟨32,11,⟨1,3⟩,⟨2,3,22⟩⟩]} = some (40,59,[1,9],[]) ∧
    snapshot {quiet with letters := [⟨32,12,⟨1,3⟩,⟨2,0,22⟩⟩]} = some (40,59,[1,9],[]) ∧
    snapshot {heard with told := [⟨0,2,26,1,⟨1,4⟩⟩]} = some (40,59,[],[1,9]) := by
  repeat' first | apply And.intro | rfl

def right (f : File) (d := lack) (q := called) :=
  canRaise c history f .claim separate q d



theorem attack :
    right quiet = some true ∧ right quiet later = some true ∧
    right heard = some false ∧ right both = some true ∧
    right quiet ⟨2,⟨1,0⟩⟩ = none ∧ right quiet ⟨1,⟨1,1⟩⟩ = none ∧
    right {quiet with issues := [lack,⟨9,⟨2,1⟩⟩]} ⟨9,⟨2,1⟩⟩ = none ∧
    snapshot {quiet with issues := []} = some (40,59,[],[]) ∧
    instruction {heard with issues := []} ⟨2,1⟩ = some (true,[],[]) ∧
    right quiet lack {called with units := 39} = none ∧
    right quiet lack {called with units := 41} = none ∧
    right quiet lack {called with source := called.source+1} = none ∧
    right quiet lack {called with creditor := 3} = none ∧
    right quiet lack {called with key := 8} = none := by
  repeat' first | apply And.intro | rfl

def paid (n : Nat) := {priorDay with what := {priorDay.what with units := n}}
def transfer (n : Nat) := {history with actual :=
  {history.actual with what := {history.actual.what with units := n}}}



theorem sourceChecks :
    snapshot quiet separate .claim (transfer 0) = none ∧
    snapshot quiet separate .claim (transfer 1) = some (1,98,[1,9],[]) ∧
    snapshot quiet separate .claim (transfer 100) = some (99,0,[1,9],[]) ∧
    snapshot quiet separate .claim {history with previous := [paid 100]} = none ∧
    interval (paid 100) = some (⟨0,0,100⟩,⟨0,0,100⟩,[1,9]) ∧
    snapshot quiet separate .claim {history with payable := .unknown} = none ∧
    ask c j.birth [priorDay] .unknown heard .claim separate = none ∧
    snapshot quiet separate .claim {history with previous := [priorDay,priorDay]} = none ∧
    snapshot quiet separate .claim {history with previous := [priorDay,{prior with uid := 51}]} =
      some (40,58,[1,9],[]) ∧
    snapshot quiet separate .claim {history with previous := [priorDay,{priorDay with uid := 51}]} = none ∧
    snapshot quiet separate .claim {history with previous := [{priorDay with uid := 5}]} = none ∧
    snapshot quiet separate .claim {history with previous := [{priorDay with deal := 12}]} = none ∧
    snapshot {quiet with agreement := true} = none ∧
    snapshot {quiet with stop := ⟨2,2⟩} = none ∧
    snapshot {quiet with p := {quiet.p with suit := some (5,⟨3,0⟩)}} = none := by
  repeat' first | apply And.intro | rfl

def limited (n : Nat) := {c with i := {c.i with totalPaymentLimit := some n}}
def underLimit (n : Nat) :=
  {heard with p := {heard.p with obligation := {heard.p.obligation with bound := n}}}

theorem limits :
    (ask (limited 80) j.birth [priorDay] .yes (underLimit 80) .claim separate).map
      (fun b => (b.inclusive,b.instruction.mustTell.map Defect.id)) =
        some (⟨99,80,20⟩,[1,9]) ∧
    (review (limited 80) history (underLimit 80) .claim separate).map
      (fun y => (y.title.successor.units,y.title.held)) = some (40,59) ∧
    (review (limited 39) history (underLimit 39) .claim separate) = none ∧
    interval (paid 99) = some (⟨1,1,99⟩,⟨1,1,99⟩,[1,9]) ∧
    snapshot quiet separate .claim {history with previous := [paid 99]} = some (1,0,[1,9],[]) ∧
    interval (paid 101) = some (⟨0,0,100⟩,⟨0,0,100⟩,[1,9]) ∧
    snapshot quiet separate .claim {history with previous := [paid 101]} = none := by
  repeat' first | apply And.intro | rfl

theorem witness :
    Facts c j.birth [priorDay] .yes heard ∧ Served .claim heard ∧ Omission.Absent quiet ∧
    ∃ z, Linked c history quiet z ∧ z.successor = called ∧ z.held = 59 ∧
      ∀ w v, canRaise c history quiet w v z.successor lack = some true ∧
        canRaise c history quiet w v z.successor later = some true := by
  have s : Omission.Absent quiet := by simp [Omission.Absent,quiet,heard,atPayment,
    Source.Tests.announcedAll,Source.Tests.heard,Source.Tests.quiet,book]
  have ok : Facts c j.birth [priorDay] .yes heard := (admissible ..).mp rfl
  have link : Linked c history quiet ⟨59,called,c.terms,j.actual.time⟩ :=
    (title_iff _ _ _ .claim separate _).mp rfl
  refine ⟨ok,(service ..).mp rfl,s,_,link,rfl,rfl,?_⟩
  intro w v
  constructor
  · exact (preservation_iff _ _ _ _ _ _ _ s).mpr ⟨⟨by decide,rfl⟩,_,link,rfl⟩
  · exact (preservation_iff _ _ _ _ _ _ _ s).mpr ⟨⟨by decide,rfl⟩,_,link,rfl⟩

end Dogma.Personal.Alert.Arrangement.Source.Surplus.Trials
