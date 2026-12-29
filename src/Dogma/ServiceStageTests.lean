import Dogma.ServiceStageRights

set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 1400000

namespace Dogma.Exchange.Batch.ServiceStage.Tests
open TierPrice (Table)
open StagePrices (Piece Act Tape proposal)

inductive Kind where | service | work | goods

def day (d : Nat) : Moment := ⟨d,0⟩
def obj : Kind → Object
  | .service => .service 8
  | .work => .work 8
  | .goods => .thing 8

def lot (k : Kind) : Bond := ⟨71,17,91,.agreement,11,22,.doAct,obj k,3⟩
def cash : Bond := ⟨72,17,91,.agreement,22,11,.doAct,.money 9,5⟩
def terms (key : Key) : List Instalments.Piece := [⟨.terms,key,none,none⟩]
def table (k : Kind) (s : Sequence) : Table :=
  ⟨{supply := ⟨lot k,true,false,false,terms 71⟩,cash := cash,divisiblePrice := true,
    sequence := s,due := day 0,conversion := .unknown},[2,1,2]⟩

def dates : Nat → Dates
  | 1 => ⟨day 1,day 4⟩
  | 2 => ⟨day 5,day 6⟩
  | _ => ⟨day 2,day 12⟩
def advanceDates : Nat → Dates
  | 1 => ⟨day 5,day 4⟩
  | 2 => ⟨day 7,day 6⟩
  | _ => ⟨day 12,day 10⟩
def allDue (_ : Nat) : Dates := ⟨day 0,day 0⟩

def piece (k : Kind) (ids : List Nat) : Piece :=
  ⟨⟨71,11,22,obj k,ids.length⟩,ids⟩
def pay (n : Nat) : Piece := ⟨⟨72,22,11,.money 9,n⟩,[]⟩
def offer (d : Nat) (p : Piece) : Item Piece := ⟨100+d,17,day d,p⟩
def takeAt (d : Nat) (p : Piece) : Item Act := ⟨100+d,17,day d,.accepted p⟩
def back (d i : Nat) : Item Act := ⟨100+d,17,day d,.returned (100+i)⟩

def order (k : Kind) (xs : Tape) (s := Sequence.calendar) : File :=
  ⟨table k s,terms 72,xs,if s = .advance then advanceDates else dates⟩
def pair13 (k : Kind) : Tape :=
  [proposal (offer 1 (piece k [1])), takeAt 2 (piece k [1]), takeAt 3 (piece k [3])]
def stream (k : Kind) :=
  order k (pair13 k ++ [back 8 2,takeAt 9 (piece k [1])])
def service := stream .service
def snap (f : File) (d : Nat) :=
  (read f (day d)).map fun w =>
    (value w,w.z.paid,balance w,earned f.a w (day d),scheduled f.a w (day d),
      specific f.a w (day d) 1,specific f.a w (day d) 3,moneyGap w (day d))
def sue (f : File) (d : Nat) (s : Side) (n : Nat) :=
  court f (day d) (TierPrice.demand f.a s n)

def two : View :=
  ⟨⟨2,0⟩,[⟨1,2,dates 1⟩,⟨3,2,dates 3⟩],[⟨2,1,dates 2⟩]⟩


theorem calendar (k : Kind) :
    snap (stream k) 1 = some (0,0,0,0,0,0,0,0) ∧
    snap (stream k) 4 = some (4,0,4,0,0,0,0,0) ∧
    snap (stream k) 5 = some (4,0,4,2,2,2,0,0) ∧
    snap (stream k) 7 = some (4,0,4,2,3,2,0,1) ∧
    snap (stream k) 8 = some (2,0,2,0,3,0,0,3) ∧
    snap (stream k) 9 = some (4,0,4,2,3,2,0,1) ∧
    snap (stream k) 12 = some (4,0,4,2,3,2,0,1) ∧
    snap (stream k) 13 = some (4,0,4,4,5,2,2,1) := by
  cases k <;> repeat' first | apply And.intro | rfl

theorem mixed (n : Nat) (r : Remedy) :
    (sue service 7 .seller n = some .pass ↔ 0 < n ∧ n ≤ 2) ∧
    (onStage service (day 7) 1 n = some .pass ↔ 0 < n ∧ n ≤ 2) ∧
    onStage service (day 7) 3 n ≠ some .pass ∧
    (sue service 13 .seller n = some .pass ↔ 0 < n ∧ n ≤ 4) ∧
    (choose service (day 7) .buyer .author r n = some .allowed ↔ n = 1) := by
  have h : Facts service (day 7) two := (read_iff ..).mp rfl
  have g : Facts service (day 13) two := (read_iff ..).mp rfl
  have short : ShortSupply service.a two (day 7) :=
    ⟨rfl,by decide,by decide,⟨_,List.Mem.head _,rfl⟩⟩
  simp only [sue,TierPrice.demand,Ne,seller h,seller g,stage_iff h,
    money_iff h rfl r n (by cases r <;> rfl),short,
    show divisible service.a.order = true from rfl,
    show earned service.a two (day 7) = 2 from rfl,
    show specific service.a two (day 7) 1 = 2 from rfl,
    show specific service.a two (day 7) 3 = 0 from rfl,
    show earned service.a two (day 13) = 4 from rfl,
    show moneyGap two (day 7) = 1 from rfl,true_or,true_and]
  omega

def otherBack := order .service (pair13 .service ++ [back 8 3])
def paidOne := order .service (pair13 .service ++ [takeAt 5 (pay 1),back 8 5])
def swapped := {paidOne with dates := fun i =>
  if i = 1 then {dates 1 with money := day 12}
  else if i = 3 then {dates 3 with money := day 4} else dates i}



theorem attackAllocation :
    snap paidOne 7 = some (4,1,3,1,2,1,0,1) ∧
    snap swapped 7 = some (4,1,3,2,3,0,2,1) ∧
    onStage swapped (day 7) 1 1 = some .early ∧
    onStage swapped (day 7) 3 2 = some .pass ∧
    snap paidOne 8 = some (4,0,4,2,3,2,0,1) ∧
    snap otherBack 8 = some (2,0,2,2,3,2,0,1) ∧
    sue otherBack 8 .seller 2 = some .pass ∧ sue service 8 .seller 2 = some .early ∧
    sue service 7 .seller 0 = some .amount ∧ sue service 7 .seller 3 = some .early ∧
    sue service 7 .seller 4 = some .early ∧ sue service 7 .seller 5 = some .insufficient ∧
    onStage service (day 7) 3 2 = some .early ∧
    onStage service (day 7) 2 1 = some .insufficient ∧
    court service (day 7) {priceClaim service.a.order 2 with against := 23} = some .wrongParty := by
  repeat' first | apply And.intro | rfl

def beforeSupply := {service with dates := fun i =>
  if i = 2 then {dates 2 with supply := day 7} else dates i}
def beforeMoney := {service with dates := fun i =>
  if i = 2 then {dates 2 with money := day 7} else dates i}
def governed (rules : Rules) :=
  {service with a := {service.a with base := {service.a.base with rules := rules}}}
def capped := governed {suspend := {mandatory := some 2}, abandon := {mandatory := some 0}}
def clause := governed {suspend := {mandatory := some 2,agreed := some 3}}
def ask (f : File) := choose f (day 7) .buyer

theorem sameCut :
    (evaluate service (day 7) .buyer .author (priceClaim service.a.order 2)).map
      (fun y => (y.cost.old.acceptedPrice,y.cost.old.moneyDue,y.cost.calendarDebt,
        y.cost.earnedDebt,y.suspend,y.abandon,y.answer)) =
    some (4,some {cash with units := 4},some {cash with units := 3},some {cash with units := 2},
      some (.fixed 1),some (.fixed 1),.pass) ∧
    ask service .author .suspend 2 = some .excluded ∧
    choose service (day 7) .seller .author .suspend 1 = none ∧
    ask beforeSupply .author .suspend 1 = some .excluded ∧
    ask beforeSupply .narrow .suspend 1 = some .excluded ∧
    ask beforeMoney .author .abandon 1 = some .excluded ∧
    ask service .narrow .abandon 1 = some .allowed ∧
    ask service .narrow .abandon 2 = some .excluded ∧
    ask service .narrow .suspend 0 = some .excluded ∧
    ask service .narrow .suspend 1 = some .unresolved ∧
    ask service .narrow .suspend 3 = some .unresolved ∧
    ask service .narrow .suspend 4 = some .excluded ∧
    ask service .plusFull .suspend 3 = some .allowed ∧
    ask service .plusFull .abandon 2 = some .excluded ∧
    ask capped .narrow .suspend 2 = some .unresolved ∧
    ask capped .narrow .suspend 3 = some .excluded ∧
    ask capped .author .suspend 1 = some .allowed ∧
    ask capped .author .abandon 1 = some .excluded ∧
    ask clause .narrow .suspend 2 = some .allowed ∧
    ask clause .narrow .suspend 3 = some .excluded ∧
    ask clause .narrow .abandon 1 = some .allowed := by
  repeat' first | apply And.intro | rfl

def original (k : Kind) :=
  {order k [takeAt 1 (piece k [1]),takeAt 2 (piece k [2])] with dates := allDue}

theorem repeated (k : Kind) (r : Remedy) :
    sue (original k) 1 .seller 2 = some .pass ∧ sue (original k) 1 .seller 3 = some .insufficient ∧
    sue (original k) 2 .seller 3 = some .pass ∧ sue (original k) 2 .seller 4 = some .insufficient ∧
    choose (original k) (day 1) .buyer .author r 3 = some .allowed ∧
    choose (original k) (day 1) .buyer .author r 4 = some .excluded ∧
    choose (original k) (day 2) .buyer .author r 2 = some .allowed ∧
    choose (original k) (day 2) .buyer .author r 3 = some .excluded := by
  cases k <;> cases r <;> repeat' first | apply And.intro | rfl

def old (f : File) := StagePrices.History.named f.ps f.xs
theorem singleDateFails :
    StagePrices.read service.a (old service) (day 7) = none ∧
    read service (day 7) = some two ∧
    StagePrices.court (stream .work).a (old (stream .work)) (day 7)
      (priceClaim (stream .work).a.order 4) = some .pass ∧
    sue (stream .work) 7 .seller 4 = some .early ∧
    StagePrices.court (stream .goods).a (old (stream .goods)) (day 7)
      (priceClaim (stream .goods).a.order 4) = some .pass ∧
    sue (stream .goods) 7 .seller 4 = some .early := by
  repeat' first | apply And.intro | rfl


theorem bridge (v : Reading) (r : Remedy) (n : Nat) :
    let f := original .work
    choose f (day 1) .buyer v r n =
      StagePrices.choose f.a (old f) (day 1) .buyer v r n ∧
    (sue f 1 .seller n = some .pass ↔
      StagePrices.court f.a (old f) (day 1) (priceClaim f.a.order n) = some .pass) := by
  have h : Facts (original .work) (day 1)
      ⟨⟨1,0⟩,[⟨1,2,allDue 1⟩],[⟨2,1,allDue 2⟩,⟨3,2,allDue 3⟩]⟩ := (read_iff ..).mp rfl
  have o : ∀ i, (original .work).a.order.lot.object ≠ .service i := by
    intro i; change Object.work 8 ≠ .service i; simp
  have d : Expired (original .work) (day 1) := fun _ => ⟨rfl,rfl⟩
  exact ⟨legacyChoice h o d rfl (by decide) .buyer v r n,legacyCourt h o d rfl .seller n⟩

def start (k : Kind) := offer 5 (piece k [1])
def riskTape (k : Kind) :=
  order k [proposal (start k),takeAt 8 (piece k [1]),back 9 8,takeAt 10 (piece k [1])] .advance
def emptyFile (k : Kind) := order k [] .advance
def firstPay := offer 1 (pay 2)
def deposit (k : Kind) :=
  order k [proposal firstPay,takeAt 2 (pay 2),back 4 2,takeAt 5 (pay 2)]
def letter : Item Refusal := ⟨206,17,day 6,⟨105,22⟩⟩



theorem initiative (k : Kind) :
    forecast (emptyFile k) .seller true (start k) = some .reversed ∧
    forecast (emptyFile k) .seller false (start k) = none ∧
    lead (emptyFile k) .seller true (start k) = none ∧
    response (emptyFile k) (day 7) (start k) (some letter) = none ∧
    lead (riskTape k) .seller true (start k) = some .reversed ∧
    lead (riskTape k) .seller false (start k) = none ∧
    lead (riskTape k) .buyer true (start k) = none ∧
    lead (stream k) .seller true (offer 1 (piece k [1])) = some .regular ∧
    forecast (riskTape k) .seller true (start k) = none ∧
    response (riskTape k) (day 5) (start k) (some letter) = some .pending ∧
    response (riskTape k) (day 7) (start k) none = some .pending ∧
    response (riskTape k) (day 7) (start k) (some letter) = some (.declined 206) ∧
    response (riskTape k) (day 8) (start k) (some letter) = none ∧
    snap (riskTape k) 7 = some (0,0,0,0,3,0,0,2) ∧
    sue (riskTape k) 7 .seller 2 = some .insufficient ∧
    sue (riskTape k) 8 .seller 2 = some .pass ∧
    sue (riskTape k) 9 .seller 2 = some .insufficient ∧
    sue (riskTape k) 10 .seller 2 = some .pass := by
  cases k <;> repeat' first | apply And.intro | rfl

theorem cashFirst (k : Kind) :
    forecast (order k []) .buyer true firstPay = some .reversed ∧
    lead (deposit k) .buyer true firstPay = some .reversed ∧
    lead (deposit k) .buyer false firstPay = none ∧
    lead (deposit k) .seller true firstPay = none ∧
    lead (order k [proposal firstPay] .advance) .buyer true firstPay = some .regular ∧
    sue (deposit k) 1 .buyer 1 = some .insufficient ∧
    sue (deposit k) 2 .buyer 1 = some .pass ∧
    sue (deposit k) 2 .buyer 2 = some .insufficient ∧
    sue (deposit k) 4 .buyer 1 = some .insufficient ∧
    sue (deposit k) 5 .buyer 1 = some .pass ∧
    sue {deposit k with dates := fun _ => ⟨day 2,day 4⟩} 2 .buyer 1 = some .early := by
  cases k <;> repeat' first | apply And.intro | rfl

def reply (u : Item Refusal) := response (riskTape .service) (day 7) (start .service) (some u)
theorem attackRefusal :
    reply {letter with uid := 105} = none ∧ reply {letter with deal := 18} = none ∧
    reply {letter with time := day 5} = none ∧ reply {letter with time := day 4} = none ∧
    reply {letter with what := ⟨104,22⟩} = none ∧ reply {letter with what := ⟨105,11⟩} = none ∧
    reply {letter with time := day 8} = some .pending ∧ reply letter = some (.declined 206) := by
  repeat' first | apply And.intro | rfl



def partialAdvance (k : Kind) :=
  order k [takeAt 1 (piece k [2]),takeAt 2 (pay 2)] .advance
def advance (d : Nat) (k : Kind) (v : Reading) (r : Remedy) (n : Nat) :=
  choose (partialAdvance k) (day d) .seller v r n

theorem inKind (k : Kind) (r : Remedy) :
    advance 7 k .author r 1 = some .excluded ∧
    advance 12 k .author r 1 = some .excluded ∧
    advance 13 k .author r 1 = some .allowed ∧
    advance 13 k .author r 2 = some .excluded ∧
    advance 13 k .narrow .suspend 2 = some .unresolved ∧
    advance 13 k .narrow .suspend 3 = some .excluded ∧
    advance 13 k .narrow .abandon 2 = some .excluded ∧
    sue (partialAdvance k) 13 .buyer 1 = some .insufficient ∧
    sue (order k [takeAt 1 (piece k [2]),takeAt 2 (pay 3)] .advance) 13 .buyer 1 = some .pass := by
  cases k <;> cases r <;> repeat' first | apply And.intro | rfl

def bad (xs : Tape) := read (order .service xs) (day 7)
def noParts :=
  {service with a := {service.a with base := {service.a.base with
    supply := {service.a.base.supply with provisions := []}}}}
theorem attackLedger :
    bad [takeAt 1 (piece .service [1,1])] = none ∧
    bad [takeAt 1 (piece .service [1]),takeAt 2 (piece .service [1])] = none ∧
    bad [takeAt 1 (piece .service [0])] = none ∧ bad [takeAt 1 (piece .service [4])] = none ∧
    bad [takeAt 1 (piece .work [1])] = none ∧ bad [takeAt 1 (piece .goods [1])] = none ∧
    bad [takeAt 1 {pay 2 with ids := [1]}] = none ∧
    bad [takeAt 1 (pay 4),takeAt 2 (pay 2)] = none ∧
    bad [takeAt 1 (pay 2),{takeAt 2 (piece .service [1]) with uid := 101}] = none ∧
    bad [proposal (start .service),back 6 5] = none ∧ bad [back 6 5] = none ∧
    bad [takeAt 1 (pay 1),back 2 1,back 3 1] = none ∧
    bad [takeAt 1 (pay 1),{back 2 1 with deal := 99}] = none ∧
    read noParts (day 2) = none ∧
    lead noParts .seller true (offer 1 (piece .service [1])) = none ∧
    read {paidOne with ps := []} (day 7) = none ∧
    read {service with a := {service.a with prices := [2,0,3]}} (day 7) = none ∧
    read {service with a := {service.a with prices := [2,1,1]}} (day 7) = none ∧
    read {service with a := {service.a with prices := [2,3]}} (day 7) = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Exchange.Batch.ServiceStage.Tests
