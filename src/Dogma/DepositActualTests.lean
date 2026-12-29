import Dogma.DepositActualClaims
import Dogma.DepositEndTests

set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace Dogma.Deposit.Actual.Tests
open Trials Price.Tests Price.Ending.Tests

def cash := Case.price stated (some d)
def undated := Case.price r (some d)
def dated (v : Moment) := Case.price (Price.Tests.endAt v) (some d)
def copied := confirm :: full
def cut : Moment := ⟨8,3⟩

theorem originalCase :
    Price.Ending.audit stated d full cut = some (.out .seller) ∧
    Price.left stated (some d) full cut = none ∧
    Price.left stated (some d) copied cut = some 0 ∧
    inspect cash full cut =
      some ⟨.lodged (.out .seller),0,0,false,false,true,none,none,some (20,.money 1,100)⟩ ∧
    inspect cash copied cut = inspect cash full cut ∧
    left cash full cut = some 0 ∧ left cash copied cut = some 0 ∧
    inspect cash copied ⟨8,2⟩ = inspect cash full ⟨8,2⟩ := by
  repeat' first | apply And.intro | rfl

theorem acceptance :
    left (.price (direct true) none) [] cut = some 0 ∧
    left (.price stated none) [] cut = some 100 ∧
    left (.price stated (some {d with accepted := false})) [] cut = some 100 ∧
    left cash full ⟨5,0⟩ = some 100 ∧ stock cash full ⟨5,0⟩ = some 0 ∧
    inspect cash full ⟨5,1⟩ = some ⟨.lodged .held,0,100,false,false,false,some true,some false,none⟩ ∧
    book (.price (direct true) (some d)) [] cut = none ∧
    book (dated ⟨5,0⟩) [] cut = none ∧ book (dated ⟨5,1⟩) [] cut = none ∧
    book (dated ⟨5,2⟩) [] cut = some (.lodged .held) := by
  repeat' first | apply And.intro | rfl

theorem threshold :
    can cash full ⟨6,2⟩ .seller = some false ∧
    inspect cash full ⟨6,3⟩ = some ⟨.lodged .held,0,100,false,false,false,some true,some true,none⟩ ∧
    recorded cash full ⟨8,1⟩ .seller = some false ∧
    inspect cash full ⟨8,2⟩ = some ⟨.lodged .held,0,100,false,false,true,some true,some true,none⟩ ∧
    can undated [] cut .seller = some false ∧
    can undated bySeller ⟨7,0⟩ .seller = some false ∧
    can undated bySeller ⟨7,1⟩ .seller = some true ∧
    left undated bySeller cut = some 0 ∧ inspect undated bySeller cut = inspect cash full cut ∧
    inspect undated full cut = none ∧ book cash [pay] cut = none := by
  repeat' first | apply And.intro | rfl

def lateRecord := act money 22 9 1 .clear
def delayed := [here money,pay,lateRecord]

theorem timing :
    book (dated cut) full cut = none ∧
    book (dated ⟨9,1⟩) full cut = none ∧
    book (dated ⟨9,1⟩) delayed ⟨9,2⟩ = none ∧
    book undated delayed ⟨9,2⟩ = none ∧
    book (dated ⟨8,2⟩) full cut = some (.lodged (.out .seller)) ∧
    can (dated cut) [here money,atEnd] ⟨8,2⟩ .seller = some false ∧
    can (dated cut) [here money,atEnd] cut .seller = some true ∧
    book (dated cut) [here money,atEnd] ⟨8,4⟩ = some (.lodged (.out .seller)) ∧
    book cash [pay,act money 33 8 4 .arrives] ⟨8,4⟩ = none := by
  repeat' first | apply And.intro | rfl

theorem conflicts :
    inspect cash bySeller ⟨7,0⟩ = inspect cash [] ⟨7,0⟩ ∧
    inspect cash bySeller ⟨7,1⟩ = none ∧ inspect cash bySeller cut = none ∧
    inspect cash delayed cut = inspect cash full cut ∧
    inspect cash delayed ⟨9,1⟩ = none ∧
    inspect undated twice ⟨7,1⟩ = inspect undated bySeller ⟨7,1⟩ ∧
    inspect undated twice ⟨7,2⟩ = none ∧
    can (dated ⟨9,1⟩) bySeller ⟨7,1⟩ .seller = none ∧
    book cash [{confirm with what := {confirm.what with account := 3}}] cut = none := by
  repeat' first | apply And.intro | rfl

def requests := [sent money,demandAt money,here money]
def branch (k : Payee) := requests ++ [disburse money k]

theorem race :
    inspect cash requests ⟨7,2⟩ = some ⟨.lodged .held,0,100,true,false,false,some true,some true,none⟩ ∧
    inspect cash requests ⟨8,1⟩ = some ⟨.lodged .held,0,100,true,true,false,some true,some true,none⟩ ∧
    inspect cash (branch .buyer) ⟨8,2⟩ = inspect cash (branch .seller) ⟨8,2⟩ ∧
    inspect cash (branch .buyer) ⟨8,2⟩ =
      some ⟨.lodged .held,0,100,true,true,true,some true,some true,none⟩ ∧
    inspect cash (branch .buyer) cut =
      some ⟨.lodged (.out .buyer),100,0,true,true,true,none,none,some (10,.money 1,100)⟩ ∧
    inspect cash (branch .seller) cut =
      some ⟨.lodged (.out .seller),0,0,true,true,true,none,none,some (20,.money 1,100)⟩ ∧
    left (dated ⟨9,1⟩) byBuyer cut = some 100 ∧ left undated byBuyer cut = some 100 ∧
    left cash [sent money,disburse money .buyer] cut = none ∧
    left cash [demandAt money,disburse money .buyer] cut = none ∧
    left cash [sent money,act money 5 8 1 (.request 44),disburse money .buyer] cut = none := by
  repeat' first | apply And.intro | rfl

theorem spent :
    inspect cash (branch .buyer ++ [atEnd]) ⟨8,4⟩ = none ∧
    inspect cash (branch .seller ++ [disburse money .buyer 4]) ⟨8,4⟩ = none ∧
    inspect cash (full ++ [atEnd]) ⟨8,4⟩ = none ∧
    inspect cash (full ++ [atEnd]) cut = inspect cash full cut ∧
    can cash (byBuyer ++ [act money 28 8 4 .arrives]) ⟨8,4⟩ .seller = none ∧
    left cash (byBuyer ++ [act money 28 8 4 .arrives]) ⟨8,4⟩ = some 100 ∧
    can cash full ⟨9,1⟩ .buyer = none ∧ stock cash full ⟨9,1⟩ = some 0 := by
  repeat' first | apply And.intro | rfl

def tampered (e : Step) := book cash [here money,e] cut

theorem identity :
    tampered {pay with what := {pay.what with towards := money.debt.debtor}} = none ∧
    tampered {pay with what := {pay.what with byParty := 99}} = none ∧
    tampered {pay with what := {pay.what with account := 77}} = none ∧
    tampered {pay with what := {pay.what with debt := 78}} = none ∧
    tampered {pay with deal := 18} = none ∧ tampered {pay with uid := 50} = none ∧
    tampered {pay with uid := d.receipt.uid} = none ∧
    tampered (act money 7 8 3 (.paid .seller (.money 2) 100)) = none ∧
    tampered (act money 7 8 3 (.paid .seller (.money 1) 99)) = none ∧
    tampered (act money 7 8 3 (.paid .seller (.money 1) 101)) = none ∧
    book cash [pay,here money] cut = none ∧
    book cash [act money 7 8 2 .arrives,pay] cut = none ∧
    book (.price stated (some {d with forWhom := 13})) full cut = none := by
  repeat' first | apply And.intro | rfl

def courtCase (ok : Bool) : Case :=
  .price {stated with office := judicial ok} (some (tender {money with office := judicial ok}))
def courthouse := {money with office := judicial true}
def viaCourt := [here courthouse,disburse courthouse .seller]

theorem office :
    book (courtCase true) viaCourt cut = some (.lodged (.out .seller)) ∧
    book (courtCase false) viaCourt cut = none ∧ book (courtCase true) full cut = none := by
  repeat' first | apply And.intro | rfl



def shares : File :=
  let v := paper.context.visit
  {paper with context := {paper.context with visit := {v with
    claim := {v.claim with claim := {paper.debt with units := 12}}}}}

def securities (f : File) : Case := .paper f (tender f) (some ⟨6,3⟩)
def paperCashier := [here shares,disburse shares .seller]
def paperBack := [sent shares,demandAt shares,disburse shares .buyer]

theorem byNumber :
    inspect (securities shares) paperCashier ⟨6,3⟩ =
      some ⟨.lodged .held,0,12,false,false,false,some true,some true,none⟩ ∧
    inspect (securities shares) paperCashier cut =
      some ⟨.lodged (.out .seller),0,0,false,false,true,none,none,some (20,.right 72,12)⟩ ∧
    inspect (securities shares) paperBack cut =
      some ⟨.lodged (.out .buyer),12,0,true,true,false,none,none,some (10,.right 72,12)⟩ ∧
    book (securities {shares with security := some 71}) paperCashier cut = none ∧
    book (securities {shares with security := none}) paperCashier cut = none ∧
    book (securities money) full cut = none ∧
    book (securities shares) [here shares,act shares 7 8 3 (.paid .seller (.right 71) 12)] cut = none ∧
    book (securities shares) [here shares,act shares 7 8 3 (.paid .seller (.money 1) 12)] cut = none ∧
    book (securities shares) [here shares,act shares 7 8 3 (.paid .seller (.right 72) 11)] cut = none ∧
    book (securities shares) [here shares,disburse shares .seller,disburse shares .buyer 4] ⟨8,4⟩ = none := by
  repeat' first | apply And.intro | rfl

def separate := promised (disable shares false) (.other 72)
def stamped := act separate 22 7 3 (.satisfied 72)

theorem paperDate :
    inspect (securities shares) (act shares 14 6 3 .clear :: paperCashier) cut = inspect (securities shares) paperCashier cut ∧
    book (securities shares) (Trials.right shares :: paperCashier) cut = none ∧
    book (.paper shares (tender shares) none) paperCashier cut = none ∧
    book (.paper shares (tender shares) none) (Trials.right shares :: paperCashier) cut =
      some (.lodged (.out .seller)) ∧
    book (.paper shares (tender shares) (some cut)) paperCashier cut = none ∧
    book (.paper shares (tender shares) (some moment)) paperCashier cut = none ∧
    book (.paper shares (tender shares) none) paperBack cut = some (.lodged (.out .buyer)) ∧
    book (securities separate) paperCashier cut = none ∧
    book (securities separate) (stamped :: paperCashier) cut = none ∧
    view separate paperCashier cut = none ∧
    view separate (stamped :: paperCashier) cut = some (.out .seller) := by
  repeat' first | apply And.intro | rfl

theorem income :
    prospect cash requests ⟨8,2⟩ .text ⟨1,5,0,0⟩ .buyer = some (10,.money 1,100,some 5) ∧
    prospect cash requests ⟨8,2⟩ .text ⟨1,5,0,0⟩ .seller = some (20,.money 1,100,none) ∧
    prospect cash requests ⟨8,2⟩ .author ⟨1,5,0,0⟩ .seller = some (20,.money 1,100,some 5) ∧
    prospect cash requests ⟨8,2⟩ .author ⟨9,5,0,0⟩ .seller = none ∧
    prospect cash full cut .author ⟨1,5,0,0⟩ .buyer = none ∧
    remaining cash full cut .text ⟨1,5,0,0⟩ = none ∧
    remaining cash full cut .author ⟨1,5,0,2⟩ = some (.seller,3) ∧
    remaining cash full cut .author ⟨1,5,0,5⟩ = some (.seller,0) ∧
    remaining cash full cut .author ⟨1,5,0,6⟩ = none ∧
    remaining cash full cut .author ⟨1,5,1,4⟩ = none ∧
    remaining cash byBuyer cut .text ⟨1,5,2,0⟩ = some (.buyer,3) ∧
    remaining (securities shares) paperCashier cut .author ⟨1,5,0,2⟩ = some (.seller,3) ∧
    remaining (securities shares) paperBack cut .text ⟨1,5,5,0⟩ = some (.buyer,0) := by
  repeat' first | apply And.intro | rfl



def collision := act money 19 8 2 .clear :: full

theorem counterexample :
    Price.sameEnd (Price.Tests.endAt ⟨8,2⟩) collision cut = true ∧
    Trace.ordered (part collision cut) = false ∧
    book (dated ⟨8,2⟩) collision cut = none ∧
    withoutClear collision = full ∧
    book (dated ⟨8,2⟩) (withoutClear collision) cut = some (.lodged (.out .seller)) := by
  repeat' first | apply And.intro | rfl

end Dogma.Deposit.Actual.Tests
