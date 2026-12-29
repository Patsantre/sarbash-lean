import Dogma.HeirPortionBounds
import Dogma.EstateHistoryTests

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace Dogma.Personal.Transfer.Heirs.HeirPortion.Tests
open History.Tests (base forty zero sixty unknown two both limit oldCash pay last transferred)
open Residual.Tests (first)
open Heirs.Tests (x c)
open Single.Tests (rates)

def direct (k n : Nat) : Item Delivery :=
  {first with what := {first.what with forKey := k, units := n}}

def earlier8 (n : Nat) := {direct 8 n with uid := 90, time := ⟨1,0⟩}
def cash8 := oldCash 5
def posted8 := Single.record two cash8 1
def history : History.Input := limit {History.Tests.other 1 with
    book := [(8,cash8)], entries := [posted8]} (some 40)
def test : Input := ⟨history,[earlier8 49],none⟩

def view (a : Input) (n := 41) (f : Option File := none) :=
  assess a forty.shape f last 7 (pay n)

def data (a : Input) (n := 41) :=
  (view a n).title.map fun y =>
    (y.2.successor.units,y.2.held,y.1.excessP,ends a y.1 y.2)

def suit (n : Nat) : Promise.Suit := ⟨1,2,100,7,.money 1,n⟩
def w39 : Routes.Tape.Balance := ⟨⟨11,0⟩,0,2⟩
def z39 := transferred 39 11
def priorTitle : Transfer.Result :=
  ⟨0,{two.principal with creditor := 2,units := 1},rates,cash8.time⟩


theorem reproduced :
    (History.balanceAt history ⟨two.file,rates⟩ ⟨0,0⟩).due = 50 ∧
    History.checkOne history ⟨0,0⟩ posted8 = false ∧
    History.assess history forty.shape none last 7 (pay 41) = ⟨true,none,none,none⟩ ∧
    (balanceAt test ⟨0,0⟩ ⟨two.file,rates⟩).due = 1 ∧
    Single.process (applied test ⟨0,0⟩ ⟨two.file,rates⟩)
      (balanceAt test ⟨0,0⟩ ⟨two.file,rates⟩) rates history.start cash8.time cash8 =
        some (⟨⟨0,0⟩,0,4⟩,priorTitle) ∧
    rebuild test ⟨0,0⟩ history.book = some [posted8] ∧
    (balanceAt test (History.prior history) ⟨two.file,rates⟩).due = 0 ∧
    check test = true ∧ used test = 1 ∧ due test = 50 ∧
    view test = ⟨true,some (suit 39),some (w39,z39),none⟩ ∧
    data test = some (39,11,2,⟨false,false,true⟩) := by
  repeat' first | apply And.intro | rfl

def forged : History.Input := {history with
  cover := {history.cover with spent := 5}, entries := [Single.record two cash8 5]}



theorem countercheck :
    (History.assess forged forty.shape none last 7 (pay 41)).request = some (suit 35) ∧
    (History.assess forged forty.shape none last 7 (pay 41)).title =
      some (⟨⟨15,0⟩,0,6⟩,transferred 35 15) ∧
    rebuild {test with h := forged} ⟨0,0⟩ forged.book = some [posted8] ∧
    view {test with h := forged} = ⟨true,none,none,none⟩ ∧
    data {test with h := forged, otherD := []} = some (35,15,6,⟨false,false,true⟩) ∧
    data {test with otherD := []} = none ∧
    data {test with otherD := [earlier8 48]} = none ∧
    data {test with otherD := [earlier8 50]} = none ∧
    data {test with otherD := [earlier8 51]} = none := by
  repeat' first | apply And.intro | rfl



theorem missingFact :
    ¬ ∃ f : History.Input → Option Promise.Suit, ∀ a : Input, f a.h = (view a).request := by
  rintro ⟨f,h⟩
  have yes : f history = some (suit 39) := h test
  have no : f history = none := h (legacy history)
  cases yes.symm.trans no

def c8 : Promise.Cover := {c with
  catalogue := [two.principal], spent := 1,
  guaranty := {c.guaranty with id := 101, scope := .specified 8, totalPaymentLimit := some 20}}
def ownCash := {cash8 with what := {cash8.what with forKey := 101}}
def separateCase (bound : Option Nat) : Input := ⟨limit {history with
  cover := c, book := [(8,ownCash)], entries := [Single.record two ownCash 1]} bound,
  [earlier8 49],some c8⟩

theorem ownLimits :
    check (separateCase (some 40)) = true ∧ used (separateCase (some 40)) = 0 ∧
    data (separateCase (some 40)) = some (40,10,1,⟨false,false,true⟩) ∧
    data (separateCase none) = some (41,9,0,⟨false,true,false⟩) ∧
    data (separateCase none) 51 = some (50,0,1,⟨true,false,false⟩) ∧
    data {test with separate := some c8} = none ∧
    data {separateCase none with separate := none} = none ∧
    data {separateCase none with separate := some {c8 with spent := 5}} = none ∧
    data {separateCase none with separate := some {c8 with
      guaranty := {c8.guaranty with id := 100}}} = none ∧
    data {separateCase none with separate := some {c8 with
      guaranty := {c8.guaranty with surety := 3}}} = none ∧
    data {separateCase none with separate := some {c8 with
      guaranty := {c8.guaranty with totalPaymentLimit := some 0}}} = none := by
  repeat' first | apply And.intro | rfl



def cash7 := {oldCash 2 with uid := 62, time := ⟨3,4⟩}
def posted7 := Single.record x cash7 2
def mixed (d : Nat) : Input := {test with h := {history with
  cover := {history.cover with spent := 3}, direct := [direct 7 d],
  book := [(8,cash8),(7,cash7)], entries := [posted8,posted7]}}

theorem seven :
    History.prior (mixed 10).h = ⟨2,1⟩ ∧ used (mixed 10) = 3 ∧ due (mixed 10) = 38 ∧
    data (mixed 10) 36 = some (36,2,0,⟨false,true,false⟩) ∧
    data (mixed 10) 37 = some (37,1,0,⟨false,true,true⟩) ∧
    data (mixed 10) 38 = some (37,1,1,⟨false,false,true⟩) ∧
    data (mixed 11) 37 = some (37,0,0,⟨true,true,true⟩) ∧
    data (mixed 11) 38 = some (37,0,1,⟨true,false,true⟩) ∧
    data (mixed 12) 36 = some (36,0,0,⟨true,true,false⟩) ∧
    data (mixed 12) 37 = some (36,0,1,⟨true,false,false⟩) ∧
    ((view (mixed 12) 37).title.map fun y => y.1.debt.free) = some 0 ∧
    data (mixed 12) 0 = none := by
  repeat' first | apply And.intro | rfl

def first8 := oldCash 2
def again8 := {cash8 with uid := 62, time := ⟨3,4⟩}
def twice : Input := {test with
  otherD := [earlier8 30,direct 8 17],
  h := {history with
    cover := {history.cover with spent := 3},
    book := [(8,first8),(8,again8)],
    entries := [Single.record two first8 2, Single.record two again8 1]}}

theorem prefixes :
    paidD twice ⟨two.file,rates⟩ = 47 ∧
    (balanceAt twice ⟨0,2⟩ ⟨two.file,rates⟩).due = 1 ∧
    issue twice ⟨0,2⟩ (8,again8) = some (Single.record two again8 1) ∧
    data twice = some (37,13,4,⟨false,false,true⟩) ∧
    data {twice with otherD := twice.otherD.reverse} = none ∧
    data {twice with h := {twice.h with
      entries := twice.h.entries.reverse, book := twice.h.book.reverse}} = none ∧
    data {twice with h := {twice.h with
      entries := [Single.record two first8 1,Single.record two again8 2]}} = none ∧
    data {twice with h := {twice.h with
      entries := [Single.record two first8 2,Single.record two again8 3],
      cover := {history.cover with spent := 5}}} = none ∧
    data {test with h := {history with direct := [direct 8 1]}} = none ∧
    data {test with otherD := [direct 7 49]} = none ∧
    data {test with h := {history with book := [(7,cash8)]}} = none ∧
    data {test with h := {history with entries := [Single.record x cash8 1]}} = none ∧
    data {test with h := {history with entries := []}} = none ∧
    data {test with h := {history with book := []}} = none ∧
    data {test with h := {history with cover := {history.cover with spent := 5}}} = none := by
  repeat' first | apply And.intro | rfl

def changePrior (e : Item Delivery) : Input := {test with
  h := {history with book := [(8,e)], entries := [Single.record two e 1]}}

def d8 := earlier8 49
def withD (e : Item Delivery) := check {test with otherD := [e]}
def withP (e : Item Delivery) := check (changePrior e)
def now (e : Item Delivery) := move test forty.shape last 7 e

theorem identification :
    withD {d8 with what := {d8.what with giver := 3}} = false ∧
    withD {d8 with what := {d8.what with recipient := 2}} = false ∧
    withD {d8 with what := {d8.what with object := .money 2}} = false ∧
    withD {d8 with deal := 12} = false ∧
    withP {cash8 with what := {cash8.what with forKey := 8}} = false ∧
    withP {cash8 with what := {cash8.what with giver := 0}} = false ∧
    withP {cash8 with what := {cash8.what with recipient := 4}} = false ∧
    withP {cash8 with what := {cash8.what with object := .money 2}} = false ∧
    withP {cash8 with deal := 12} = false ∧
    now {pay 41 with what := {(pay 41).what with forKey := 7}} = none ∧
    now {pay 41 with what := {(pay 41).what with giver := 0}} = none ∧
    now {pay 41 with what := {(pay 41).what with recipient := 5}} = none ∧
    now {pay 41 with what := {(pay 41).what with object := .money 2}} = none ∧
    now {pay 41 with deal := 12} = none ∧
    move test forty.shape last 8 (pay 41) = none ∧
    check {test with h := {history with second := none}} = false ∧
    check {test with h := {history with second := some ⟨x.file,rates⟩}} = false ∧
    check {test with h := {history with
      cover := {history.cover with catalogue := [x.principal,two.principal,two.principal]}}} = false ∧
    check {test with h := {history with
      cover := {history.cover with catalogue := [x.principal]}}} = false := by
  repeat' first | apply And.intro | rfl

theorem datesAndNumbers :
    withD {d8 with time := ⟨0,0⟩} = false ∧
    withD {d8 with time := history.notice.event.happened} = false ∧
    withD {d8 with time := ⟨1,3⟩} = false ∧
    withP {cash8 with time := history.start} = false ∧
    withP {cash8 with time := last} = false ∧
    now {pay 41 with time := history.cut} = none ∧
    now {pay 41 with time := ⟨3,6⟩} = none ∧
    withD {d8 with uid := cash8.uid} = false ∧
    now {pay 41 with uid := cash8.uid} = none ∧
    now {pay 41 with uid := d8.uid} = none ∧
    check {mixed 10 with otherD := [{d8 with uid := first.uid}]} = false ∧
    data {test with otherD := [d8,{d8 with uid := 92,time := last}]} = none ∧
    data {test with otherD := [d8,{d8 with uid := 92,time := ⟨3,6⟩}]} = data test ∧
    check {test with h := {history with
      second := some ⟨{two.file with born := history.notice.event.happened},rates⟩}} = false ∧
    check {test with h := {history with
      second := some ⟨two.file,{rates with due := last}⟩}} = false := by
  repeat' first | apply And.intro | rfl

def stopped := {test with h := limit history (some 1)}
def paid := {test with h := {history with direct := [direct 7 50]}}
def wrong := {test with h := {history with notice := History.Tests.wrongDead.notice}}

theorem pleaAndDemand :
    check stopped = true ∧ view stopped = ⟨true,none,none,none⟩ ∧
    check paid = true ∧ view paid = ⟨true,none,none,none⟩ ∧
    view wrong = ⟨false,none,none,none⟩ ∧
    view {test with h := {history with notice := History.Tests.noProof.notice}} =
      ⟨false,none,none,none⟩ ∧
    view {test with h := {history with notice := History.Tests.uncertain.notice}} =
      ⟨true,none,none,none⟩ ∧
    view {test with h := {history with ordinary := .unknown}} =
      ⟨true,some (suit 39),none,none⟩ ∧
    History.barred history {History.target history with raisedBy := 4} = false ∧
    History.barred history {History.target history with against := 4} = false ∧
    History.barred history {History.target history with principal := 8} = false ∧
    History.barred history {History.target history with estate := 17} = false ∧
    History.barred history {History.target history with instrument := 101} = false ∧
    History.barred (other test ⟨two.file,rates⟩)
      {History.target history with principal := 8} = true := by
  repeat' first | apply And.intro | rfl

def report (g : File) := ((view test 41 (some g)).detail.map fun d =>
  (d.rightOfSurety,d.available,d.leastLoss,d.transfer.held))

theorem inventories :
    report zero = some (39,0,39,11) ∧ report forty = some (39,40,0,11) ∧
    report sixty = some (39,60,0,11) ∧
    report {forty with rows := forty.rows.reverse} = report forty ∧
    view test 41 (some unknown) = view test ∧
    view test 41 (some History.Tests.blocked) = view test ∧
    view test 41 (some History.Tests.unrelated) = view test ∧
    view test 41 (some {forty with verifiedTotal := 41}) = view test ∧
    (view (legacy base) 50 (some forty)).request = some (suit 50) ∧
    ((view (legacy base) 50 (some forty)).detail.map History.Account.leastLoss) = some 10 ∧
    ((view (mixed 10) 41 (some zero)).detail.map History.Account.rightOfSurety) = some 39 := by
  repeat' first | apply And.intro | rfl

def line8 : History.Line := ⟨two.file,rates⟩

theorem oneEstate :
    History.Possible history z39 forty 1 39 ∧
    JointRoom test line8 z39 forty 0 39 0 1 ∧
    JointRoom test line8 z39 forty 11 28 0 1 ∧
    ¬ JointRoom test line8 z39 forty 1 39 0 1 ∧
    ¬ JointRoom test line8 z39 forty 0 38 1 0 ∧
    ¬ JointRoom test line8 z39 forty 0 40 0 0 := by
  simp only [History.possible_iff,joint_iff]
  decide

theorem totalNeeded (g : File) :
    JointRoom test line8 z39 g 11 39 0 1 ↔ 51 ≤ estate g := by
  have h := bothInFull test forty.shape g last 7 (pay 41) w39 z39 line8 rfl rfl
  change JointRoom test line8 z39 g 11 39 0 1 ↔ 50 + 50 ≤ 0 + 49 + estate g at h
  rw [h]
  omega

theorem legacyChecks :
    Companion (legacy History.Tests.mixed) ∧
    view (legacy History.Tests.mixed) 50 (some forty) =
      History.assess History.Tests.mixed forty.shape (some forty) last 7 (pay 50) ∧
    data (legacy History.Tests.mixed) 50 = some (48,0,2,⟨true,false,false⟩) ∧
    data (legacy History.Tests.once) 50 = some (49,0,1,⟨true,false,false⟩) ∧
    data (legacy History.Tests.one) 50 = some (49,0,1,⟨true,false,false⟩) ∧
    data (legacy History.Tests.raw) = none ∧
    data (legacy History.Tests.double) = none := by
  have ok : Companion (legacy History.Tests.mixed) := (companion_iff _).mp rfl
  exact ⟨ok,compatible _ _ _ _ _ _ ok,rfl,rfl,rfl,rfl,rfl⟩

end Dogma.Personal.Transfer.Heirs.HeirPortion.Tests
