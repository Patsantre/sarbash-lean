import Dogma.PrincipalCapClaims
import Dogma.CaptionScopeTests
import Dogma.JointPrincipalTests

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7000000

namespace Dogma.Personal.Routes.JointPrincipal.Caption.PrincipalCap.Cases
open Scope.Examples (deed loss t row askD askP joint payD payP wd wp full bare onlyLoss)
open Promise.Portfolio (Credit setup)
open Promise.Portfolio.Articles (Bill accept maximum)

def given : Rules := ⟨.pool,.documented,.documented⟩
def usual : Rules := ⟨.pool,.capitalFirst,.capitalFirst⟩
def reverseD : Rules := ⟨.pool,.secondFirst,.capitalFirst⟩
def fixed : Rules := ⟨.fixed ⟨70,10⟩,.capitalFirst,.capitalFirst⟩

def contract (n a lim spent : Nat) : File :=
  let f := loss n a true
  let i := {f.cover.guaranty with totalPaymentLimit := some lim}
  {f with cover := {f.cover with spent := spent, guaranty := i}}

def big := contract 70 30 80 0
def small := contract 3 7 8 0
def atDay (n : Nat) : Moment := ⟨n,2⟩
def run (f : File) (r : Rules) (es : List Row) :=
  evaluate f r t (named f.component es)
def query (f : File) (r : Rules) (s : Side) (x : Parts) (es : List Row) :=
  ask f r t (named f.component es) s x
def start (f : File) (r : Rules) := calculate f r t []
def figures (a : Report) :=
  (a.window.due,a.debtor.maximum,a.surety.maximum,a.window.unsecured,a.window.limitLeft)
def first : Parts := ⟨70,10⟩
def alternate : Parts := ⟨60,20⟩
def tooMuch : Parts := ⟨70,11⟩
def eight : Parts := ⟨3,5⟩
def zero : Parts := ⟨0,0⟩

theorem bothAddresses :
    start big given = some ⟨10,5,.damages,⟨12,31,zero,100⟩,⟨13,47,zero,80⟩,
      ⟨full,full,80⟩⟩ ∧
    (start big given).map (fun a => a.window.maxima.length) = some 21 ∧
    Scope.ask big t [] .debtor full = none ∧ Scope.ask big t [] .surety first = none ∧
    Scope.ask big t [] .surety tooMuch = none ∧
    query big given .debtor full [] = some true ∧ query big given .surety first [] = some true ∧
    query big given .surety tooMuch [] = some false ∧
    query big given .surety alternate [] = some true ∧
    query big given .surety ⟨50,30⟩ [] = some true ∧
    query big given .surety ⟨60,19⟩ [] = some true ∧
    query big given .surety ⟨71,9⟩ [] = some false ∧
    query big given .surety ⟨49,31⟩ [] = some false ∧
    query big given .surety zero [] = some false ∧
    query big given .debtor ⟨71,29⟩ [] = some false := by
  repeat' first | apply And.intro | rfl

theorem smallLoss :
    (start small given).map figures = some (⟨3,7⟩,10,8,2,8) ∧
    (start small given).map (fun a => a.window.maxima.length) = some 3 ∧
    query small given .surety eight [] = some true ∧
    query small given .surety ⟨3,6⟩ [] = some false ∧
    query small given .surety ⟨1,7⟩ [] = some true ∧
    query small given .surety ⟨2,6⟩ [] = some true ∧
    run small given [row 5 (joint eight eight)] = some (beginAt small.columns) ∧
    run small given [row 5 (joint ⟨3,7⟩ eight)] = some (beginAt small.columns) := by
  repeat' first | apply And.intro | rfl

section Interest
open JointPrincipal.Tests (cap cut atPos join)
def both8 := atPos 6 (join eight eight)

theorem oldInterest :
    JointPrincipal.evaluate (cap 10) cut [both8] = some (beginAt (cap 10)) ∧
    JointPrincipal.evaluate (cap 8) cut [both8] = none ∧
    Caption.evaluate (standard (cap 8)) cut (named .interest [both8]) = none ∧
    evaluate (standard (cap 8)) given cut (named .interest [both8]) =
      some (beginAt (cap 8)) ∧
    evaluate (standard (cap 8)) given cut (named .damages [both8]) = none ∧
    ask (standard (cap 8)) given cut [] .surety eight = some true ∧
    ask (standard (cap 8)) given cut [] .surety ⟨3,6⟩ = some false := by
  repeat' first | apply And.intro | rfl
end Interest

def joined := row 5 (joint full first)
def borrower := row 6 (payD 1001 ⟨20,0⟩)
def guarantor := row 6 (payP 1001 ⟨20,0⟩)
def receipt := row 7 (payP 1002 ⟨50,30⟩)
def history := [joined,borrower,receipt]
def inspect (u : Nat) :=
  (calculate big usual (atDay u) (named .damages history)).map figures

theorem chronology :
    inspect 5 = some (full,100,80,20,80) ∧
    inspect 6 = some (⟨50,30⟩,80,80,0,80) ∧ inspect 7 = some (zero,0,0,0,0) ∧
    calculate big usual t (named .damages history) =
      some ⟨10,5,.damages,⟨12,31,⟨20,0⟩,0⟩,⟨13,47,⟨50,30⟩,0⟩,⟨zero,zero,0⟩⟩ ∧
    query big usual .surety first [joined] = some true ∧
    query big usual .surety first [joined,borrower] = some false ∧
    query big usual .surety ⟨50,30⟩ [joined,borrower] = some true ∧
    query big usual .debtor ⟨0,1⟩ history = some false ∧
    run big usual [borrower,row 7 (askP first)] = none ∧
    run big usual [row 5 (askP first),borrower] = run big usual [borrower] ∧
    run big usual [row 5 (askD full),row 6 (askP first)] = some (beginAt big.columns) ∧
    run big usual [row 5 (askP alternate),row 6 (askD full)] = some (beginAt big.columns) ∧
    run big usual [row 5 (joint full tooMuch)] = none := by
  repeat' first | apply And.intro | rfl

def summary (f : File) (r : Rules) (es : List Row) :=
  (calculate f r t (named f.component es)).map figures

theorem expenditure :
    summary big usual [guarantor] = some (⟨50,30⟩,80,60,20,60) ∧
    summary big usual [row 6 (payD 82 ⟨21,0⟩)] = some (⟨49,30⟩,79,79,0,80) ∧
    summary big usual [row 6 (payP 82 first)] = some (⟨0,20⟩,20,0,20,0) ∧
    query big usual .debtor ⟨0,20⟩ [row 6 (payP 82 first)] = some true ∧
    query big usual .surety ⟨0,1⟩ [row 6 (payP 82 first)] = some false ∧
    query big usual .surety ⟨50,10⟩ [guarantor] = some true ∧
    query big usual .surety ⟨50,11⟩ [guarantor] = some false ∧
    summary (contract 70 30 80 1) given [] = some (full,100,79,21,79) ∧
    query (contract 70 30 80 1) given .surety first [] = some false ∧
    query (contract 70 30 80 1) given .surety ⟨70,9⟩ [] = some true ∧
    summary (contract 70 30 80 80) given [] = some (full,100,0,100,0) ∧
    summary (contract 70 30 0 0) given [] = some (full,100,0,100,0) ∧
    start (contract 70 30 80 81) given = none := by
  repeat' first | apply And.intro | rfl

def loss20 := row 6 (payD 1001 ⟨0,20⟩)
def payAlt := row 6 (payP 1001 alternate)
def onlyPrice := row 6 (payD 1001 ⟨70,0⟩)

theorem differentOrders :
    query big usual .surety alternate [] = some true ∧
    query big fixed .surety alternate [] = some false ∧
    query big fixed .surety first [] = some true ∧
    summary big fixed [borrower] = some (⟨50,30⟩,80,60,20,80) ∧
    summary big usual [borrower] = some (⟨50,30⟩,80,80,0,80) ∧
    summary big reverseD [loss20] = some (⟨70,10⟩,80,80,0,80) ∧
    run big usual [loss20] = none ∧ run big reverseD [borrower] = none ∧
    summary big given [loss20] = some (⟨70,10⟩,80,80,0,80) ∧
    run big usual [payAlt] = none ∧
    summary big given [payAlt] = some (⟨10,10⟩,20,0,20,0) ∧
    summary big {usual with surety := .secondFirst} [row 5 (payP 32 ⟨50,30⟩)] =
      some (⟨20,0⟩,20,0,20,0) ∧
    start big {fixed with split := .fixed ⟨70,11⟩} = none ∧
    start big {fixed with split := .fixed ⟨71,9⟩} = none ∧
    start big {fixed with split := .fixed ⟨70,9⟩} = none := by
  repeat' first | apply And.intro | rfl

theorem exclusions :
    summary bare usual [borrower] = some (⟨50,30⟩,80,50,30,100) ∧
    summary onlyLoss usual [borrower] = some (⟨50,30⟩,80,30,50,30) ∧
    query bare given .surety ⟨49,1⟩ [borrower] = some false ∧
    query onlyLoss given .surety ⟨0,30⟩ [borrower] = some true ∧
    query onlyLoss given .surety ⟨1,29⟩ [borrower] = some false ∧
    run bare given [payAlt] = none ∧
    summary onlyLoss usual [row 5 (payP 91 ⟨0,20⟩)] = some (⟨70,10⟩,80,10,70,10) ∧
    summary big given [onlyPrice] = some (⟨0,30⟩,30,30,0,80) ∧
    query (Scope.Examples.cap 69) given .surety ⟨69,0⟩ [] = some true ∧
    query (Scope.Examples.cap 69) given .surety ⟨70,0⟩ [] = some false := by
  repeat' first | apply And.intro | rfl

def wrong := row 6 (.pay .surety 1001 ⟨31,13,10,.money 5,20⟩ ⟨20,0⟩)
def payAgain := row 7 (payP 1001 ⟨50,30⟩)
def over := row 8 (payP 1003 ⟨0,1⟩)
def pCash (q : Parts) := row 7 (payP 1002 q)



theorem attacks :
    (start big given).map (fun a => a.window.joint full first) = some true ∧
    (start big given).map (fun a => a.window.collect full first) = some false ∧
    (start big given).map (fun a => a.window.collect ⟨0,20⟩ first) = some true ∧
    (start big given).map (fun a => a.window.collect ⟨20,0⟩ first) = some false ∧
    (start big given).map (fun a => a.window.collect ⟨20,0⟩ ⟨50,30⟩) = some true ∧
    run big given [row 5 (payD 20 full),pCash first] = none ∧
    run big given [guarantor,pCash ⟨50,11⟩] = none ∧
    run big given [borrower,pCash first] = none ∧
    run big given [pCash tooMuch] = none ∧
    run big given [row 5 (askP tooMuch)] = none ∧
    run big given [row 5 (askP zero)] = none ∧
    run big given (history ++ [over]) = none ∧
    run big given [borrower,payAgain] = none ∧
    run big given [borrower,{receipt with uid := borrower.uid}] = none ∧
    run big given [borrower,{receipt with time := borrower.time}] = none ∧
    run big given [wrong] = none ∧
    run big given [row 6 (.ask .surety (wd 80) first)] = none ∧
    run big given [row 6 (.ask .surety {wp 80 with account := 31} first)] = none ∧
    run big given [row 6 (.ask .surety {wp 80 with currency := 6} first)] = none ∧
    evaluate big given t (named .interest history) = none ∧
    ask big given (atDay 10) [] .debtor full = none ∧
    start {big with special := .unknown} given = none ∧
    start {big with cover := {big.cover with guaranty := {deed 80 with route := .subsidiary}}}
      given = none := by
  repeat' first | apply And.intro | rfl


def credit : Credit :=
  ⟨{big.cover.guaranty with scope := .allExistingAndFuture,business := true},
    5,true,true,big.cover.signed,big.packet.cut,.yes,[]⟩
def bill : Bill := ⟨big.packet.debt.file,⟨70,0,0,30,0⟩⟩
def common := Book.file credit bill big.packet.due
def accepted (p : Parts) := accept credit 80 [bill] (Book.vector p)

theorem sameCase :
    common.cover = setup credit ∧
    Scope.ask common credit.cut [] .surety first = none ∧
    maximum credit 80 [bill] = some 80 ∧
    accepted first = true ∧ accepted alternate = true ∧ accepted tooMuch = false ∧
    accepted ⟨60,19⟩ = false ∧
    ask common given credit.cut [] .surety first = some true ∧
    ask common given credit.cut [] .surety alternate = some true ∧
    ask common given credit.cut [] .surety tooMuch = some false ∧
    ask common given credit.cut [] .surety ⟨60,19⟩ = some true ∧
    ask common given credit.cut [] .debtor full = some true := by
  repeat' first | apply And.intro | rfl

theorem eachVector (y : Parts) :
    accepted y = true ↔ (y.capital,y.interest) ∈
      (view common given (beginAt common.columns)).maxima :=
  Book.articles_iff (c := credit) (n := 80) (b := bill) (d := big.packet.due)
    (r := given) rfl rfl rfl rfl rfl rfl ((qualify_iff common).mp rfl) y

theorem witness :
    Allowed big usual t (named .damages history)
      ⟨⟨⟨0,20⟩,0,0⟩,startAt 0⟩ ∧
    Both big usual (beginAt big.columns) full alternate ∧
    ¬ Both big usual (beginAt big.columns) full tooMuch := by
  have h : evaluate big usual t [] = some (beginAt big.columns) := rfl
  exact ⟨(evaluate_iff ..).mp rfl,(jointQuery h ..).mp rfl,
    fun k => Bool.noConfusion ((jointQuery h ..).mpr k)⟩



theorem singleReport :
    (calculate big given t []).map (fun a =>
      (a.window.secured,a.window.unsecured,a.debtor.maximum,a.surety.maximum,a.jointLimit,
       a.window.ask .surety first,a.window.ask .surety tooMuch,a.window.ask .surety alternate,
       a.window.ask .debtor full,a.window.joint full alternate,a.window.collect full alternate)) =
      some (80,20,100,80,100,true,false,true,true,true,false) := rfl

theorem range (a b : Nat) :
    (a,b) ∈ (view big given (beginAt big.columns)).maxima ↔
    50 ≤ a ∧ a ≤ 70 ∧ 10 ≤ b ∧ b ≤ 30 ∧ a + b = 80 := by
  change (a,b) ∈ plan 80 70 30 ↔ _
  rw [plan_iff]
  omega

def previous20 (key : Option Key) : Credit :=
  {credit with journal := [⟨221,83,⟨4,3⟩,⟨31,4,.principal,20,key⟩⟩]}

def before (key : Option Key) := Book.file (previous20 key) bill big.packet.due

theorem priorPayments :
    maximum (previous20 none) 80 [bill] = some 80 ∧
    maximum (previous20 (some 47)) 80 [bill] = some 60 ∧
    summary (before none) given [] = some (⟨50,30⟩,80,80,0,80) ∧
    summary (before (some 47)) given [] = some (⟨50,30⟩,80,60,20,60) ∧
    summary (before none) given [] = summary common given [borrower] ∧
    summary (before (some 47)) given [] = summary common given [guarantor] ∧
    summary big given [borrower,receipt] = some (zero,0,0,0,0) ∧
    summary big given [row 5 (payP 1002 ⟨50,30⟩),borrower] = some (zero,0,0,0,0) ∧
    run big usual [row 5 (payP 1002 ⟨50,30⟩),borrower] = none ∧
    summary small usual [row 5 (payD 111 ⟨2,0⟩)] = some (⟨1,7⟩,8,8,0,8) ∧
    summary small usual [row 5 (payP 111 ⟨2,0⟩)] = some (⟨1,7⟩,8,6,2,6) := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Routes.JointPrincipal.Caption.PrincipalCap.Cases
