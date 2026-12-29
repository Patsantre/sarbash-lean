import Dogma.DefencePriorityChange
import Dogma.PleaRestrictionTests

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3500000
namespace Dogma.DefencePriority.Tests
open Personal Personal.Promise Personal.Plea Personal.Plea.Bargain
open Personal.Promise.Window (names)



def x := Signed.Trial.few
def sub := {names with guaranty := {names.guaranty with route := .subsidiary}}
def absent := Signed.EvidenceFile.absent (Signed.ref x sub)
def base : Case := ⟨x,sub,absent,false,false,none⟩
def solid := {base with cover := names}
def limit : Moment := ⟨6,9⟩
def later : Moment := ⟨6,10⟩
def soon : Moment := ⟨5,4⟩
def first : Secondary.Call := ⟨30,11,⟨5,1⟩,⟨0,1,7,80,some limit⟩⟩
def reply (n : Nat) (t : Moment) : Secondary.Answer :=
  ⟨31,11,⟨5,2⟩,⟨30,0,1,n,some t⟩⟩
def paper (t : Moment) : Record :=
  {letters := ⟨first,none⟩,account := ⟨0,1,7,11,1,t,true,0⟩,counter := none}
def put (t : Moment) (w : Record) (n := 80) : Filing :=
  ⟨100,⟨32,11,t,⟨1,2,7,30,1,n⟩⟩,some w⟩
def waiting (t : Moment) := put t (paper t)
def ask (f : Case) (q : Filing) (n : Nat) :=
  answer f .uncovered q .combined .silent n

theorem wind22 :
    x.record.atTime = due base ∧ due base = ⟨5,0⟩ ∧
    recover sub (apparent x) x.record.atTime = some ⟨1,2,100,7,.money 1,80⟩ ∧
    Signed.inspect x sub absent = some (Signed.asText []) ∧ protection x = 12 ∧
    sub.guaranty.route.available {reply := .refused} 80 = 80 ∧
    sub.guaranty.route.available {reply := .reasonableTimeExpired} 80 = 80 ∧
    Signed.answer x sub .clause absent .silent 12 = none ∧
    Signed.answer x sub .combined absent .silent 12 = none ∧
    Signed.answer x names .combined absent .silent 12 = some ⟨8,12,12,false,68⟩ ∧
    ask base (waiting x.record.atTime) 12 = none ∧
    ask base (waiting limit) 12 = none ∧
    ask base (waiting later) 12 = some ⟨8,12,12,false,68⟩ ∧
    ask base (waiting later) 13 = none ∧
    answer base .uncovered (waiting later) .clause .waivedObjections 12 =
      some ⟨8,12,12,false,68⟩ ∧
    answer base .uncovered (waiting later) .combined .admittedDebt 12 =
      some ⟨8,12,12,false,68⟩ ∧
    ask base (waiting later) 0 = some ⟨8,0,12,false,80⟩ := by
  repeat' first | apply And.intro | rfl

def shipment (n : Nat) := {x with record := {x.record with events := [Bargain.Tests.got n]}}
def supplied (n : Nat) := {base with sale := shipment n}


theorem changedUnit :
    Signed.inspect (shipment 69) sub absent = some (Signed.asText []) ∧
    protection (shipment 69) = 11 ∧
    Signed.answer (shipment 69) sub .combined absent .silent 11 = none ∧
    Signed.answer (shipment 69) names .combined absent .silent 11 = some ⟨8,11,11,false,69⟩ ∧
    Signed.answer (shipment 69) names .combined absent .silent 12 = none ∧
    ask (supplied 69) (waiting later) 12 = none ∧
    ask (supplied 69) (waiting later) 11 = some ⟨8,11,11,false,69⟩ ∧
    ask (supplied 50) (waiting later) 30 = some ⟨8,30,30,false,50⟩ ∧
    ask (supplied 80) (waiting later) 1 = none ∧
    ask (supplied 80) (waiting later) 0 = some ⟨8,0,0,false,80⟩ ∧
    ask {base with sale := Signed.Trial.sale} (waiting later) 80 = some ⟨8,80,80,false,0⟩ := by
  repeat' first | apply And.intro | rfl

def response (t : Moment) (r : Secondary.Answer) (n := 80) :=
  put t {paper t with letters := ⟨first,some r⟩} n

theorem receiptBoundary :
    ask base (response soon (reply 80 ⟨5,3⟩)) 12 = some ⟨8,12,12,false,68⟩ ∧
    ask base (response soon (reply 80 soon)) 12 = none ∧
    ask base (response soon (reply 80 ⟨5,5⟩)) 12 = none ∧
    ask base (response later (reply 0 limit)) 12 = none ∧
    ask base (response ⟨6,11⟩ (reply 0 later)) 12 = some ⟨8,12,12,false,68⟩ ∧
    ask base (response soon (reply 79 ⟨5,3⟩)) 12 = none ∧
    ask base (response soon (reply 79 ⟨5,3⟩) 79) 12 = some ⟨8,12,12,false,68⟩ ∧
    ask base (response later (reply 81 limit)) 12 = none ∧
    ask base {waiting later with prior := none} 12 = none := by
  repeat' first | apply And.intro | rfl

def alterCall (c : Secondary.Call) := put later {paper later with letters := ⟨c,none⟩}
def alterDemand (d : Demand) := {waiting later with demand := d}
def second := (waiting later).demand
def cap := {sub with guaranty := {sub.guaranty with totalPaymentLimit := some 10}}
def small := {base with cover := cap, document := .absent (Signed.ref x cap)}

theorem groundAndParties :
    source base = .pact ∧ source solid = .regular ∧
    source {solid with statutory := true} = .statute ∧
    ask solid (waiting later) 12 = none ∧
    ask {solid with statutory := true} (waiting later) 12 = some ⟨8,12,12,false,68⟩ ∧
    ask {base with specialOrder := true} (waiting later) 12 = none ∧
    ask base (alterCall {first with time := ⟨4,9⟩}) 12 = none ∧
    ask base (alterCall {first with deal := 12}) 12 = none ∧
    ask base (alterCall {first with what := {first.what with key := 8}}) 12 = none ∧
    ask base (alterCall {first with what := {first.what with debtor := 3}}) 12 = none ∧
    ask base (alterCall {first with what := {first.what with creditor := 4}}) 12 = none ∧
    ask base (alterDemand {second with what := {second.what with against := 3}}) 12 = none ∧
    ask base (alterDemand {second with what := {second.what with principalCall := 33}}) 12 = none ∧
    ask base {waiting later with instrument := 101} 12 = none ∧
    ask {base with document := .pending} (waiting later) 12 = none ∧
    ask small (waiting later) 12 = none ∧
    ask small (put later (paper later) 10) 12 = some ⟨8,12,12,false,10⟩ := by
  repeat' first | apply And.intro | rfl

def asset (owner n : Nat) : Offset.Claim :=
  { b := ⟨19,12,28,.agreement,1,owner,.doAct,.money 1,n⟩,term := .on ⟨5,0⟩ }
def cash (n : Nat) :=
  {paper later with account := {(paper later).account with available := n}}
def pendingOffset (n : Nat) := {paper later with counter := some (asset 0 n)}
def face : Suit := ⟨1,2,100,7,.money 1,80⟩
def examine (w : Record) := check .uncovered (relation base later face) (due base) w second

theorem means :
    examine (pendingOffset 80) = some ⟨80,80,80,0⟩ ∧
    examine (cash 80) = some ⟨80,80,80,0⟩ ∧
    examine (cash 0) = some ⟨80,80,0,80⟩ ∧
    ask base (put later (pendingOffset 80)) 12 = none ∧
    ask base (put later (cash 80)) 12 = none ∧
    ask base (put later (cash 0)) 12 = some ⟨8,12,12,false,68⟩ ∧
    ask base (put later {pendingOffset 80 with letters := ⟨first,some (reply 80 limit)⟩}) 12
      = none ∧
    ask base (put later {paper later with counter := some {asset 0 80 with
      term := .on ⟨7,1⟩}}) 12 = some ⟨8,12,12,false,68⟩ ∧
    ask base (put later {paper later with counter := some {asset 0 80 with
      bars := [.agreement]}}) 12 = some ⟨8,12,12,false,68⟩ ∧
    ask base (put later {cash 0 with account := (paper limit).account}) 12 = none ∧
    examine (pendingOffset 30) = some ⟨80,80,30,50⟩ ∧
    ask base (put later (pendingOffset 30) 50) 12 = some ⟨8,12,12,false,50⟩ ∧
    ask base (put later (pendingOffset 30) 51) 12 = none ∧
    answer base .exhaust (put later (pendingOffset 30) 1) .combined .silent 1 = none ∧
    answer base .complete (put later (pendingOffset 30)) .combined .silent 12 =
      some ⟨8,12,12,false,68⟩ := by
  repeat' first | apply And.intro | rfl



def circle : NewParty.Circle := ⟨some [3],none,true,100,45,2,1⟩
def shift : Item Change := ⟨45,11,⟨7,0⟩,⟨money x,3,[circle]⟩⟩
def history := {base with transfer := some shift}
def afterTime : Moment := ⟨9,0⟩
def fresh : Secondary.Call := ⟨50,11,⟨7,1⟩,⟨3,1,7,80,some ⟨8,9⟩⟩⟩
def newPaper : Record :=
  { letters := ⟨fresh,none⟩, account := ⟨3,1,7,11,1,afterTime,true,0⟩, counter := none }
def again (w : Record) : Filing := ⟨100,⟨52,11,afterTime,⟨1,2,7,50,1,80⟩⟩,some w⟩
def prior := waiting later
def next := again newPaper

theorem onOneCase :
    occurred history later = none ∧
    (relation history later face).debt = money x ∧
    (relation history afterTime face).debt = Cession.replace (money x) .debtor 3 ∧
    ask history prior 12 = some ⟨8,12,12,false,68⟩ ∧ ask history prior 13 = none ∧
    ask history next 12 = some ⟨8,12,12,false,68⟩ ∧ ask history next 13 = none ∧
    ask history (again {newPaper with letters :=
      ⟨{fresh with what := {fresh.what with debtor := 0}},none⟩}) 12 = none ∧
    ask history (again {newPaper with letters :=
      ⟨{fresh with time := later},none⟩}) 12 = none ∧
    ask history (put afterTime {newPaper with letters := ⟨first,none⟩}) 12 = none ∧
    ask history (put later (pendingOffset 80)) 12 = none ∧
    ask history (again {newPaper with counter := some (asset 0 80)}) 12 =
      some ⟨8,12,12,false,68⟩ ∧
    ask history (again {newPaper with counter := some (asset 3 80)}) 12 = none := by
  repeat' first | apply And.intro | rfl

theorem bothDirections (n : Nat) :
    (∃ r, ask history prior n = some r) ↔ (∃ r, ask history next n = some r) := by
  have p : Eligible history .uncovered prior := (access_iff ..).mp rfl
  have q : Eligible history .uncovered next := (access_iff ..).mp rfl
  have noBan : Unrestricted history prior := ⟨rfl,rfl⟩
  exact (sameLimit (f := history) (q₀ := prior) (q₁ := next) (m := shift) rfl rfl p q noBan rfl).2.2.2 .combined
    (by decide) n .silent .silent

def alter (cs : List NewParty.Circle) :=
  {history with transfer := some {shift with what := {shift.what with circles := cs}}}
def lateGoods : Item Delivery := {Bargain.Tests.got 1 with uid := 81,time := ⟨8,0⟩}
def supplemented := {history with sale := {x with record :=
  {x.record with events := [Bargain.Tests.got 68,lateGoods]}}}



theorem falsification :
    ask (alter []) prior 12 = some ⟨8,12,12,false,68⟩ ∧
    ask (alter []) next 12 = none ∧
    ask (alter [{circle with explicit := false}]) next 12 = none ∧
    ask (alter [{circle with atSigning := some [4]}]) next 12 = none ∧
    ask (alter [{circle with security := 101}]) next 12 = none ∧
    ask (alter [{circle with transfer := 46}]) next 12 = none ∧
    ask supplemented prior 12 = some ⟨8,12,12,false,68⟩ ∧
    ask supplemented next 12 = none ∧
    ask supplemented next 11 = some ⟨8,11,11,false,69⟩ := by
  repeat' first | apply And.intro | rfl




theorem diagnostics :
    access base .uncovered (waiting limit) = false ∧
    access base .uncovered prior = true ∧
    access {base with document := .pending} .uncovered prior = true ∧
    ask {base with document := .pending} prior 0 = none ∧
    access {base with cover := {sub with guaranty :=
      {sub.guaranty with activeOn := fun day => decide (day < 6)}}} .uncovered prior = false ∧
    access {base with cover := {sub with words := .document 12}} .uncovered prior = false ∧
    ask base prior 13 = none ∧
    answer {base with document := Signed.Trial.paper} .uncovered prior .clause .silent 11 = none ∧
    answer {base with document := Signed.Trial.paper} .uncovered prior .combined .silent 11 =
      some ⟨8,11,12,true,69⟩ ∧
    ask base prior 11 = some ⟨8,11,12,false,69⟩ := by
  repeat' first | apply And.intro | rfl

theorem compareAdmitted (n : Nat) (r : Report) :
    ask base prior n = some r ↔
      Signed.answer (atDate base later) names .combined absent .silent n = some r :=
  afterAccess base .uncovered prior .combined .silent n r ((access_iff ..).mp rfl) rfl rfl

theorem noAutomaticDischarge (v : Secondary.Means.Reading) :
    let a := relation base later face
    let c := offset a (due base) (pendingOffset 80) second
    let z := Stop.sized .balance v .mayFile a.bound a.debt.units c
    c = 80 ∧ z.debt = 80 ∧ z.withheld = 80 ∧
    admits v a (due base) (pendingOffset 80) second = false := by
  exact (fullStay v (relation base later face) (due base) (pendingOffset 80) second
    (by decide)).mp ⟨asset 0 80,rfl,(Secondary.Means.could_iff ..).mp rfl,by decide⟩

end Dogma.DefencePriority.Tests
