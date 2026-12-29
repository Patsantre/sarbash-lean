import Dogma.GroundOutstandingBill



set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
namespace Dogma.Overdue.GroundOutstanding.Tests
open Period (Case)
open GroundProof (Record)
open PublicationFile (Papers)

def debt : Bond := {Trials.debt with debtor := 31, creditor := 32, units := 100}
def day : Moment := ⟨5,4⟩
def stamp : Moment := ⟨5,2⟩
def wire (n : Nat) (toWho := 32) (atTime := Moment.mk 5 1) (id := 17) : Item Delivery :=
  ⟨id,debt.deal,atTime,⟨debt.key,31,toWho,.money 9,n⟩⟩
def story (x : Cause) (r : Record) (xs : List (Item Delivery) := [])
    (t := stamp) : Case :=
  ⟨⟨⟨debt,x,some 5,.yes,0,0,0⟩,xs,6,none⟩,
    ⟨debt,22,⟨5,7⟩,some 5,⟨21,1,t,r⟩,none⟩,day,6,⟨6,9⟩⟩
def kept (n : Nat) (e := Evidence.no) (xs : List (Item Delivery) := []) (t := stamp) :=
  story .retention (.held n e) xs t
def avoid (n : Nat) (e := Evidence.yes) (xs : List (Item Delivery) := []) (t := stamp) :=
  story .evasion (.returnDue n e) xs t

def place : Forum := ⟨32,.individual 7⟩
def sheet (xs : List Publication) (x : Option Special := none) : Papers :=
  ⟨⟨place,5,6,⟨5,3⟩,.yes⟩,⟨place,xs,x⟩⟩
def low := Trials.rate 7 5 5 5 600
def high := Trials.rate 7 6 6 6 800
def prices := sheet [low,high]
def amount (c : Case) (form := Form.current) (p := prices) (t := Timing.byDay) :=
  bill form t .quotation c Trials.responsible p 2 (fun _ => 2)
def base (c : Case) (d := 5) (form := Form.current) :=
  daily form .quotation c Trials.responsible d

def ordinaryCase := kept 100

theorem heldEdge :
    amount ordinaryCase = some 7 ∧ amount (kept 101) = some 7 ∧
    amount (kept 99) = none ∧ amount (kept 100 .yes) = none ∧
    amount (kept 100 .unknown) = none ∧ amount (kept 100 .conflict) = none ∧
    amount {ordinaryCase with fact := {ordinaryCase.fact with debt := {debt with creditor := 33}}} = none ∧
    amount {ordinaryCase with fact := {ordinaryCase.fact with dated := ⟨6,10⟩}} = none ∧
    amount {ordinaryCase with fact := {ordinaryCase.fact with dated := ⟨6,9⟩}} = some 7 := by
  repeat' first | apply And.intro | rfl

theorem returnEdge :
    amount (avoid 100) = some 7 ∧ amount (avoid 100 .unknown) = none ∧
    amount (avoid 100 .no) = none ∧ amount (avoid 101) = none ∧
    amount (story .evasion (.held 100 .no)) = none ∧
    amount (avoid 100 .yes [wire 100 33]) = some 7 ∧
    amount (avoid 100 .yes [wire 100 32 day]) = none ∧
    amount (avoid 100 .yes [wire 100 32 ⟨6,2⟩]) = some 7 ∧
    amount (avoid 100 .yes [wire 100 32 ⟨5,5⟩]) = some 3 := by
  repeat' first | apply And.intro | rfl

def forty := wire 40
def hold (n : Nat) := kept n .no [forty]
def give (n : Nat) := avoid n .yes [forty]

theorem boundaries :
    left (hold 60) = 60 ∧ left (give 60) = 60 ∧
    amount (hold 59) = none ∧ amount (hold 60) = some 4 ∧ amount (hold 61) = some 4 ∧
    amount (give 59) = none ∧ amount (give 60) = some 4 ∧ amount (give 61) = none ∧
    base (give 60) = some 60 ∧ base (give 60) 6 = some 60 ∧
    base (hold 61) = some 60 ∧
    amount (hold 100) = some 4 ∧ amount (give 100) = none ∧
    amount (hold 100) .original = some 4 ∧ amount (give 100) .original = some 4 ∧
    amount (hold 60) .original = none ∧ amount (give 60) .original = none := by
  repeat' first | apply And.intro | rfl

def reverseHold (n : Nat) := kept n .no [wire 40 32 stamp] forty.time
def reverseGive (n : Nat) := avoid n .yes [wire 40 32 stamp] forty.time

theorem swap :
    left (reverseHold 60) = 100 ∧ left (reverseGive 60) = 100 ∧
    amount (reverseHold 60) = none ∧ amount (reverseGive 60) = none ∧
    amount (reverseHold 100) = some 4 ∧ amount (reverseGive 100) = some 4 ∧
    base (reverseHold 100) = some 60 ∧ base (reverseGive 100) = some 60 ∧
    amount (avoid 60 .yes [wire 40 32 stamp]) = some 4 ∧
    amount (avoid 60 .yes [wire 40 32 ⟨5,3⟩]) = none ∧
    amount (avoid 100 .yes [wire 40 32 ⟨5,3⟩]) = some 4 ∧
    amount (avoid 100 .yes [wire 40 32 ⟨5,5⟩]) = some 5 ∧
    base (avoid 100 .yes [wire 40 32 ⟨5,5⟩]) = some 100 ∧
    base (avoid 100 .yes [wire 40 32 ⟨5,5⟩]) 6 = some 60 := by
  repeat' first | apply And.intro | rfl

def redirect := {forty with what := {forty.what with forKey := 3}}
def changed (e : Item Delivery) := avoid 60 .yes [e]
def refCase := give 60
def wrongId (k : Key) := changed {forty with uid := k}
def after (n : Nat) (t := Moment.mk 5 8) := wire n 32 t 18

theorem names :
    amount (wrongId 19) = some 4 ∧ amount (wrongId 21) = none ∧ amount (wrongId 22) = none ∧
    amount {refCase with fact := {refCase.fact with decision := 21}} = none ∧
    amount {refCase with fact := {refCase.fact with evidence :=
      {refCase.fact.evidence with deal := 8}}} = none ∧
    amount {refCase with fact := {refCase.fact with debt := {debt with units := 60}}} = none ∧
    amount (avoid 60 .yes [forty, {after 9 with uid := 17}]) = none ∧
    amount (avoid 60 .yes [after 9,forty]) = none ∧
    amount (avoid 60 .yes [forty,after 1 forty.time]) = none ∧
    amount (avoid 60 .yes [forty,{redirect with uid := 22, time := ⟨5,9⟩}]) = none := by
  repeat' first | apply And.intro | rfl

theorem destination :
    amount (changed forty) = some 4 ∧ amount (changed redirect) = none ∧
    amount (avoid 100 .yes [redirect]) = some 7 ∧
    amount (changed {forty with deal := 2}) = none ∧
    amount (changed {forty with what := {forty.what with giver := 30}}) = none ∧
    amount (changed (wire 40 33)) = none ∧ amount (avoid 100 .yes [wire 40 33]) = some 7 ∧
    amount (changed {forty with what := {forty.what with object := .money 8}}) = none ∧
    amount (changed (wire 0)) = none ∧
    amount (avoid 0 .yes [wire 100]) = none ∧ amount (kept 100 .no [wire 101]) = none ∧
    amount (avoid 60 .yes [wire 25 32 ⟨4,7⟩,wire 15 32 ⟨5,1⟩ 18]) = some 4 := by
  repeat' first | apply And.intro | rfl

def reason (z : Basis) := {refCase with book := {refCase.book with reason := z}}
def alternate (b : Bond) :=
  {ordinaryCase with
    book := {ordinaryCase.book with reason := {ordinaryCase.book.reason with debt := b}}
    fact := {ordinaryCase.fact with debt := b}}

theorem prerequisites :
    amount (kept 60 .unknown [forty]) = none ∧ amount (avoid 60 .conflict [forty]) = none ∧
    amount (story .retention (.returnDue 60 .yes) [forty]) = none ∧
    amount (story .evasion (.held 60 .no) [forty]) = none ∧
    amount (reason {refCase.book.reason with established := .unknown}) = none ∧
    amount (reason {refCase.book.reason with gain := 200, cash := 500}) = some 4 ∧
    ready .current (alternate debt) = true ∧
    ready .current (alternate {debt with object := .thing 9}) = false ∧
    ready .current (alternate {debt with debtor := 32}) = false ∧
    amount (avoid 60 .yes [forty] ⟨5,5⟩) = none ∧
    amount {refCase with fact := {refCase.fact with dated := ⟨5,3⟩}} = none ∧
    amount {refCase with fact := {refCase.fact with first := none}} = none ∧
    amount {refCase with book := {refCase.book with complete := 5}} = none ∧
    amount {refCase with throughDay := 4} = none ∧ base refCase 7 = none ∧
    bill .current .byDay .quotation refCase (fun _ => .no) (sheet []) 2 (fun _ => 2) = some 0 ∧
    bill .current .byDay .quotation refCase (fun _ => .unknown) prices 2 (fun _ => 2) = none := by
  repeat' first | apply And.intro | rfl

def first59 := Form.part ⟨40,99⟩ .yes
def last59 := Form.part ⟨41,100⟩ .yes
def nextPay (n : Nat) := avoid 59 .yes [forty,after n]



theorem portions :
    amount (give 59) = none ∧ amount (give 59) first59 = some 4 ∧
    base (hold 59) 5 first59 = some 59 ∧ base (give 59) 5 last59 = some 59 ∧
    base (nextPay 10) 6 first59 = some 49 ∧ base (nextPay 10) 6 last59 = some 50 ∧
    base (nextPay 59) 6 first59 = some 0 ∧ base (nextPay 59) 6 last59 = some 1 ∧
    daily first59 .quotation (nextPay 59) (fun _ => .unknown) 6 = some 0 ∧
    daily last59 .quotation (nextPay 59) (fun _ => .unknown) 6 = none ∧
    amount (give 59) (.part ⟨40,99⟩ .unknown) = none ∧
    amount (give 59) (.part ⟨39,98⟩ .yes) = none ∧
    amount (give 61) (.part ⟨40,101⟩ .yes) = none ∧
    amount (give 0) (.part ⟨40,40⟩ .yes) = none ∧
    amount (avoid 59 .yes [forty,after 59 ⟨5,3⟩]) first59 = none ∧
    base (avoid 59 .yes [forty,after 59 ⟨5,3⟩]) 5 last59 = some 1 := by
  repeat' first | apply And.intro | rfl

def clockAt (n : Nat) := Timing.precise (fun _ => n) n
def terms : Special := ⟨.agreement,debt,6,6,6,.yes,1400⟩
def shorter := {refCase with book := {refCase.book with limit := some ⟨.law,5⟩}}

theorem pricing :
    amount refCase = some 4 ∧
    amount refCase .current (sheet [{high with lo := 5}]) = some 5 ∧
    amount refCase .current (sheet [low]) = none ∧
    amount shorter .current (sheet [low]) = some 2 ∧
    amount refCase .current (sheet [low,{high with known := 7}]) = none ∧
    amount refCase .current (sheet [low,{high with market := 8}]) = none ∧
    amount refCase .current (sheet [low,high,{high with rate := 700}]) = none ∧
    amount refCase .current (sheet [{low with known := 6},high]) = some 4 ∧
    amount refCase .current prices (clockAt 9) = some 4 ∧
    amount refCase .current prices (clockAt 10) = none ∧
    amount {refCase with asOf := ⟨6,10⟩} .current prices (clockAt 10) = some 4 ∧
    amount refCase .current (sheet [low,high] (some terms)) = some 6 ∧
    amount refCase .current (sheet [low,high] (some terms)) (.precise (fun _ => 1) 10) = none ∧
    amount refCase .current (sheet [low,high]
      (some {terms with debt := {debt with units := 60}})) = some 4 := by
  repeat' first | apply And.intro | rfl

def choice (e : Evidence) (atPos : Nat) :=
  amount refCase .current (sheet [low,high] (some {terms with justified := e}))
    (.precise (fun _ => 1) atPos)

theorem known :
    choice .yes 9 = some 6 ∧ choice .yes 10 = none ∧
    choice .no 9 = some 4 ∧ choice .no 10 = none ∧
    choice .unknown 9 = none ∧
    amount refCase .current (sheet [low,high]
      (some {terms with debt := {debt with key := 99}})) (.precise (fun _ => 1) 10) = some 4 ∧
    amount refCase .current {prices with place := {prices.place with known := ⟨6,10⟩}} = none := by
  repeat' first | apply And.intro | rfl



theorem witnesses :
    Whole (hold 60) ∧ Whole (give 60) ∧ Portion (give 59) ⟨40,99⟩ .yes ∧
      ¬ ∃ p, Portion (give 61) p .yes := by
  refine ⟨(current_iff _).mp rfl,(current_iff _).mp rfl,(part_iff ..).mp rfl,?_⟩
  rintro ⟨p,h⟩
  obtain ⟨_,_,_,lim,⟨q,x,lo⟩,_,r⟩ := h
  have paid40 : 40 = q := (received_iff ..).mpr x
  change p.hi ≤ 100 at lim
  change ProofOf .evasion (.returnDue 61 .yes) (p.hi - p.lo) at r
  simp [ProofOf] at r
  omega

end Dogma.Overdue.GroundOutstanding.Tests
