import Dogma.ReturnAndLossNet
import Dogma.InterestReceiptsTests

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
namespace Dogma.Cession.Exchange.ReturnAndLoss.Tests
open Bank (Need)
open Bank.Receipts (Book Finance relief assess gross)
open Bank.Receipts.Tests (three four note paid60 principal ten seen)
open Bank.Tests (loan)
open Exchange.Trials (payIn defect)




def sale := Exchange.Trials.f (.sale 1 60 ⟨9,1⟩) 100
def flaw := {defect with known := ⟨20,2⟩}
def time (n : Nat) : Moment := ⟨22,n⟩
def notes := [note three 0 0 10,note four 0 0 10]
def raw := [paid60,loan.issue,principal (time 0),three,four]
def service : Item Delivery := ⟨94,300,time 3,⟨301,6,10,.money 1,2⟩⟩
def voucher : Voucher := ⟨sale.m,23,88,service,seen,.yes,0,0⟩
def wire (id pos k n : Nat) (who := 3) : Item Delivery :=
  ⟨id,23,time pos,⟨k,who,6,.money 1,n⟩⟩
def keys : Routing := ⟨25,26,28,none⟩
def dossier (es : Entries) (docs : List Voucher) (cut := 7) (ps := [paid60]) : Inventory :=
  let b : Book := ⟨sale,flaw,time cut,seen,ps,⟨sale.right,es,some (time 7)⟩⟩
  ⟨b,{ten with closed := some (time 7)},notes,1,300,301,10,docs,some (time 7)⟩
def caseAt (xs : Entries) (cut := 7) := dossier (raw ++ service :: xs) [voucher] cut
def initial := caseAt []
def back := wire 91 4 25 60
def fee3 := wire 92 5 26 3
def cover := wire 95 6 28 2
def fee4 := wire 93 7 26 4
def part := [back,fee3,cover]
def allPaid := part ++ [fee4]
def third := wire 93 7 26 4 8
def route (e : Evidence) : Routing :=
  {keys with third := some ⟨sale.m,88,third,seen,e⟩}
def old (i : Inventory) := relief i.b i.f i.ns .list
def net (i : Inventory) (p := keys) (u := false) :=
  (run i .list p u).map Statement.net
def claim9 : Basis := ⟨6,3,88,60,7,2⟩
def paidLine (n : Nat) : Line := ⟨n,n,⟨n,0,0⟩⟩
def partialReport : Statement :=
  ⟨claim9,paidLine 60,⟨3,3,⟨3,4,0⟩⟩,paidLine 2⟩
def fullReport : Statement := ⟨claim9,paidLine 60,paidLine 7,paidLine 2⟩

theorem old_and_new :
    old initial = some ⟨6,3,60,some 7⟩ ∧
    audit initial .list = some (.invalid (.due 60 9)) ∧
    basis initial .list = some claim9 ∧
    run initial .list keys false =
      some ⟨claim9,⟨0,0,⟨0,60,0⟩⟩,⟨0,0,⟨0,7,0⟩⟩,⟨0,0,⟨0,2,0⟩⟩⟩ ∧
    net initial = some 69 ∧ basis initial .together = none := by
  repeat' first | apply And.intro | rfl

theorem witness : Correct (caseAt part) .list keys false partialReport ∧
    Correct (caseAt allPaid) .list keys false fullReport :=
  ⟨(run_iff ..).mp rfl,(run_iff ..).mp rfl⟩

theorem both_directions (s : Statement) :
    Correct (caseAt part) .list keys false s ↔ s = partialReport := by
  exact ⟨fun h => unique_answer h witness.1,fun h => h.symm ▸ witness.1⟩

theorem received :
    net (caseAt part) = some 4 ∧ net (caseAt allPaid) = some 0 ∧
    net (caseAt allPaid 6) = some 4 ∧ net (caseAt allPaid 5) = some 6 ∧
    net (caseAt allPaid 4) = some 9 ∧ net (caseAt allPaid 3) = some 69 ∧
    run (caseAt allPaid) .list keys false = some fullReport ∧
    run (caseAt part) .list keys false = some partialReport ∧
    old (caseAt allPaid) = old initial ∧ old (caseAt part) = old initial ∧
    audit (caseAt allPaid) .list = audit initial .list := by
  repeat' first | apply And.intro | rfl


def original (es : Entries) (cut := 6) := dossier (raw ++ es) [] cut
def earlyBack := wire 91 3 25 60
def early3 := wire 92 4 26 3
def early4 := wire 93 5 26 4
theorem refund70 :
    basis (original []) .list = some ⟨6,3,88,60,7,0⟩ ∧
    net (original [earlyBack,early3]) = some 4 ∧
    net (original [earlyBack,early3,early4] 4) = some 4 ∧
    net (original [earlyBack,early3,early4] 5) = some 0 ∧
    net (original [wire 91 3 27 60,early3]) = some 64 ∧
    net (original [earlyBack,wire 92 4 27 3]) = some 7 := by
  repeat' first | apply And.intro | rfl

def disputable := caseAt (part ++ [third])
def choices (x : Evidence) :=
  (outcomes disputable .list (route x)).map fun r => (r.1,r.2.net)

theorem third_party :
    choices .unknown = [(false,4),(true,0)] ∧ choices .no = [(false,4)] ∧
    choices .yes = [(true,0)] ∧ choices .conflict = [] ∧
    run disputable .list (route .unknown) false =
      some {partialReport with interest := ⟨7,3,⟨3,4,0⟩⟩} ∧
    run disputable .list (route .unknown) true = some fullReport ∧
    net disputable = some 4 ∧ net (caseAt allPaid) (route .yes) true = none ∧
    net disputable {keys with third := some ⟨sale.m,89,third,seen,.yes⟩} true = none := by
  repeat' first | apply And.intro | rfl



def excess := caseAt [back,wire 92 5 26 9]
theorem separated :
    incomingTotal excess excess.b.s.entries = 69 ∧
    incomingTotal (caseAt allPaid) (caseAt allPaid).b.s.entries = 69 ∧
    run excess .list keys false =
      some ⟨claim9,paidLine 60,⟨9,9,⟨7,0,2⟩⟩,⟨0,0,⟨0,2,0⟩⟩⟩ ∧
    net excess = some 2 ∧ net (caseAt [wire 91 4 25 69]) = some 9 ∧
    net (caseAt [wire 91 4 27 69]) = some 69 ∧
    net (caseAt [fee3,cover,fee4]) = some 60 ∧
    net (caseAt [back,fee3,wire 95 6 26 2,fee4]) = some 2 := by
  repeat' first | apply And.intro | rfl




def projection (i : Inventory) :=
  (assess i.b i.f i.ns .list,audit i .list,incomingTotal i i.b.s.entries)

theorem no_decoder :
    ¬ ∃ g : Option Report × Option Title × Nat → Option Nat, ∀ i : Inventory,
      Admissible i .list → Route i keys false → g (projection i) = net i := by
  rintro ⟨g,k⟩
  have yes := k (caseAt allPaid) witness.2.1.1 witness.2.2.1
  have diff : Correct excess .list keys false
      ⟨claim9,paidLine 60,⟨9,9,⟨7,0,2⟩⟩,⟨0,0,⟨0,2,0⟩⟩⟩ :=
    (run_iff ..).mp separated.2.2.1
  have no := k excess diff.1.1 diff.2.1
  have eq : projection (caseAt allPaid) = projection excess := by rfl
  have absurd : some 0 = some 2 :=
    received.2.1.symm.trans (yes.symm.trans ((congrArg g eq).trans
      (no.trans separated.2.2.2.1)))
  contradiction


theorem ceiling (ns : List Need) (v c k r d)
    (h : relief initial.b initial.f ns v = some ⟨c,k,r,some d⟩) : d ≤ 7 := by
  obtain ⟨_,_,facts,_,x⟩ := (Bank.Receipts.demand_iff ..).mp ((Bank.Receipts.relief_iff ..).mp h)
  obtain ⟨q,a⟩ := facts.1
  have n : d + Return.sum Need.included ns + Return.sum Need.anyway ns = 7 :=
    x.2.2.2.trans (Bank.Receipts.outlay_eq a)
  omega

def changeDoc (w : Voucher) := {initial with docs := [w]}
def changeEvent (e : Item Delivery) :=
  dossier (raw ++ [e]) [{voucher with payment := e}]
def wrong (e : Item Delivery) := {e with what := {e.what with recipient := 8}}

theorem cases_of_proof :
    net {initial with docs := []} = none ∧
    net {initial with docs := [voucher,voucher]} = none ∧
    net (dossier raw [voucher]) = none ∧
    net (changeDoc {voucher with cause := 89}) = none ∧
    net (changeDoc {voucher with contract := 24}) = none ∧
    net (changeDoc {voucher with move := {sale.m with next := 8}}) = none ∧
    net (changeDoc {voucher with causal := .unknown}) = none ∧
    net (changeDoc {voucher with causal := .no}) = none ∧
    net (changeDoc {voucher with available := time 2}) = none ∧
    net (changeDoc {voucher with available := ⟨23,3⟩}) = none ∧
    net (changeDoc {voucher with payment := {service with uid := 97}}) = none ∧
    net (changeEvent (wrong service)) = none ∧
    net (changeEvent {service with what := {service.what with object := .money 2}}) = none ∧
    net (changeEvent {service with what := {service.what with giver := 5}}) = none ∧
    net (changeEvent {service with deal := 301}) = none ∧
    net (changeEvent {service with what := {service.what with forKey := 302}}) = none ∧
    net (caseAt [] 2) = none ∧ net {initial with closed := none} = none := by
  repeat' first | apply And.intro | rfl



def wrongBank : Inventory :=
  {dossier [paid60,loan.issue,principal (time 0),three,wrong four,service] [voucher]
    with ns := [note three 0 0 10,note (wrong four) 0 0 10]}
def disputedRight : Item Delivery := ⟨65,17,⟨20,1⟩,⟨7,8,6,.money 1,4⟩⟩
def absent : Inventory :=
  dossier [paid60,disputedRight,loan.issue,principal (time 0),three,four,service] [voucher]

theorem false_positive :
    audit wrongBank .list = some (.invalid (.due 60 9)) ∧
    audit (changeEvent (wrong service)) .list = some (.invalid (.due 60 9)) ∧
    old wrongBank = some ⟨6,3,60,none⟩ ∧ old absent = some ⟨6,3,60,none⟩ ∧
    old (changeEvent (wrong service)) = some ⟨6,3,60,some 7⟩ ∧
    net wrongBank = none ∧ net absent = none ∧
    net {initial with ns := [note three 0 0 10]} = none ∧
    net {initial with b := {initial.b with u := {flaw with failure := .unknown}}} = none ∧
    net {initial with f := {initial.f with relied := .unknown}} = none ∧
    net {initial with ns := [note three 0 0 10,{note four 0 0 10 with forced := .unknown}]} =
      none := by
  repeat' first | apply And.intro | rfl

def lowPrice (n : Nat) :=
  {dossier [payIn n,loan.issue,principal (time 0),three,four,service]
    [{voucher with included := 1}] 7 [payIn n] with ns := [note three 0 1 10,note four 0 0 10]}

theorem deductions :
    basis (changeDoc {voucher with anyway := 2}) .list = some ⟨6,3,88,60,7,0⟩ ∧
    net (changeDoc {voucher with anyway := 2,included := 1}) = none ∧
    basis {initial with ns := [note three 2 0 10,note four 0 1 10]} .list =
      some ⟨6,3,88,60,4,2⟩ ∧
    old (lowPrice 1) = some ⟨6,3,1,some 6⟩ ∧
    basis (lowPrice 1) .list = none ∧
    audit (lowPrice 1) .list = some (.invalid .assess) ∧
    basis (lowPrice 2) .list = some ⟨6,3,88,2,6,1⟩ ∧
    net (lowPrice 2) = some 9 ∧
    basis (lowPrice 29) .list = some ⟨6,3,88,29,6,1⟩ := by
  repeat' first | apply And.intro | rfl

def doubled := caseAt [back,fee3,{cover with uid := fee3.uid}]
def beforeCharge :=
  {dossier [paid60,loan.issue,principal (time 0),three,
    {fee3 with time := time 2},{four with time := time 3},{service with time := time 4}]
    [{voucher with payment := {service with time := time 4}}]
    with ns := [note three 0 0 10,note {four with time := time 3} 0 0 10]}
def beforeService :=
  dossier (raw ++ [wire 95 3 28 2,{service with time := time 4}])
    [{voucher with payment := {service with time := time 4}}]

theorem collisions :
    net (caseAt [back,back]) = none ∧ net doubled = none ∧
    net (caseAt [{back with uid := 94}]) = none ∧
    net (caseAt [{back with uid := 71}]) = none ∧
    net (changeEvent {service with uid := 83}) = none ∧
    net (changeEvent {service with uid := 81}) = none ∧
    net (changeEvent {service with uid := 11}) = none ∧
    net (caseAt part) {keys with fee := 25} = none ∧
    net (caseAt part) {keys with fee := 28} = none ∧
    net (caseAt part) {keys with extra := 24} = none ∧
    net (caseAt [back,{fee3 with time := time 4}]) = none ∧
    basis beforeCharge .list = some claim9 ∧ net beforeCharge = none ∧
    basis beforeService .list = some claim9 ∧ net beforeService = none ∧
    net (caseAt [back,wrong fee3,cover]) = some 7 ∧
    net (caseAt [back,{fee3 with deal := 24},cover]) = some 7 ∧
    net (caseAt [back,{fee3 with what := {fee3.what with object := .money 2}},cover]) =
      some 7 := by
  repeat' first | apply And.intro | rfl


theorem no_mixing :
    ¬ ∃ s, Correct disputable .list (route .unknown) false s ∧
      Correct disputable .list (route .unknown) true s := by
  rintro ⟨s,a,b⟩
  have x := (run_iff ..).mpr a
  have y := (run_iff ..).mpr b
  have bad := third_party.2.2.2.2.1.symm.trans
    (x.trans (y.symm.trans third_party.2.2.2.2.2.1))
  contradiction

def returnedByBank : Item Delivery := ⟨93,100,time 7,⟨102,9,6,.money 1,4⟩⟩
def splitPrice : Inventory :=
  let ps := [payIn 59,{payIn 1 with uid := 72,time := ⟨9,2⟩}]
  dossier (ps ++ [loan.issue,principal (time 0),three,four,service] ++ allPaid)
    [voucher] 7 ps
def second : Item Delivery := {service with uid := 96,time := time 4}
def multi := dossier (raw ++ [service,second]) [voucher,{voucher with payment := second}]

theorem more_rows :
    net splitPrice = some 0 ∧ basis splitPrice .list = some claim9 ∧
    net {splitPrice with b := {splitPrice.b with ps := [payIn 59]}} = none ∧
    net (caseAt [returnedByBank]) = none ∧
    net (caseAt [{returnedByBank with deal := 300}]) = some 69 ∧
    basis multi .list = some ⟨6,3,88,60,7,4⟩ ∧
    net {multi with docs := [voucher]} = none ∧
    net {multi with docs := [{voucher with payment := second},voucher]} = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Exchange.ReturnAndLoss.Tests
