import Dogma.DepositExchangeMutual
import Dogma.CompetingRequests

set_option autoImplicit false
namespace Dogma.Deposit.ExchangePlan.Tests
open Trials
open Directions.Matter.Competition (share)

def sale := contract false none
def reg (key : Key) := act realty 18 6 9 (.title key)
def cashBook (k : Payee) :=
  [reg 80,sent realty,demandAt realty,here realty,disburse realty k]
def cash (k : Payee) : Plan := ⟨realty,tender realty,.sale sale,cashBook k⟩
def cut : Moment := ⟨8,3⟩
def auditedCash (k : Payee) := saleCheck realty (tender realty) (cashBook k) cut sale


theorem b863_cash :
    compulsory realty = true ∧ registered (cashBook .buyer) cut sale = true ∧
    auditedCash .seller = some (.out .seller) ∧ auditedCash .buyer = some (.out .buyer) ∧
    saleCheck realty (tender realty) (cashBook .buyer ++ [disburse realty .seller 4])
      ⟨8,4⟩ sale = none ∧
    Returned.strict realty (tender realty) (cashBook .buyer) cut sale false =
      some ⟨.refunded,100,true⟩ := by
  repeat' first | apply And.intro | rfl

def saleTape (xs : Tape) : Plan := {cash .buyer with tape := xs}

theorem witnesses :
    Facts (cash .buyer) cut ∧ Facts (cash .seller) cut ∧
    Holding (cash .buyer) ⟨8,2⟩ ∧ ¬Exited (cash .buyer) ⟨8,2⟩ := by
  unfold Holding
  rw [← sound_iff,← sound_iff,← held_iff,← ended_iff]
  repeat' first | apply And.intro | rfl | decide

theorem registration :
    observe (cash .buyer) ⟨5,0⟩ = none ∧
    observe (cash .buyer) ⟨5,1⟩ = some .held ∧
    mayAsk (cash .buyer) ⟨6,8⟩ .seller = false ∧
    duty (cash .buyer) ⟨6,8⟩ = none ∧
    mayAsk (cash .buyer) ⟨6,9⟩ .seller = true ∧
    duty (cash .buyer) ⟨6,9⟩ = some ⟨40,20,1,.money 1,100,.reserve⟩ ∧
    ready (cash .buyer) ⟨6,9⟩ .recall .seller = false ∧
    requests (cash .buyer) ⟨7,2⟩ = [] ∧
    mayAsk (cash .buyer) ⟨7,2⟩ .buyer = true ∧
    ready (cash .buyer) ⟨7,2⟩ .recall .buyer = false ∧
    ready (cash .buyer) ⟨8,1⟩ .recall .buyer = true ∧
    ready (cash .buyer) ⟨8,1⟩ .protect .buyer = false ∧
    ready (cash .buyer) ⟨8,1⟩ .protect .seller = false ∧
    observe (cash .buyer) ⟨8,1⟩ = some .held := by
  repeat' first | apply And.intro | rfl

def beforeCash : Sheet :=
  ⟨.held,[⟨6,9⟩],[(5,⟨8,1⟩,true)],true,true,true,true,
    some ⟨40,20,1,.money 1,100,.deliver⟩,true,none⟩

def afterCash (k : Payee) : Sheet :=
  ⟨.out k,[⟨6,9⟩],[(5,⟨8,1⟩,true)],false,false,false,false,none,true,
    if k = .seller then some .seller else none⟩

theorem same_statement :
    evaluate (cash .buyer) ⟨8,2⟩ .recall = some beforeCash ∧
    evaluate (cash .buyer) ⟨8,2⟩ .protect = some {beforeCash with refundReady := false} ∧
    (∀ r, evaluate (cash .seller) ⟨8,2⟩ r = evaluate (cash .buyer) ⟨8,2⟩ r) := by
  refine ⟨rfl,rfl,fun r => ?_⟩
  exact snapshot (cash .seller) ⟨8,2⟩ r (cashBook .buyer) rfl

theorem two_continuations :
    evaluate (cash .seller) cut .protect = some (afterCash .seller) ∧
    evaluate (cash .seller) cut .recall = some (afterCash .seller) ∧
    evaluate (cash .buyer) cut .recall = some (afterCash .buyer) ∧
    evaluate (cash .buyer) cut .protect = some {afterCash .buyer with accepted := false} ∧
    settled realty (.out .buyer) = 0 ∧ settled realty (.out .seller) = 100 ∧
    Returned.strict realty (tender realty) (cashBook .buyer) cut sale true =
      some ⟨.refunded,100,false⟩ := by
  repeat' first | apply And.intro | rfl

def shares (n : Nat) (k : Payee) : Plan :=
  ⟨share,tender share,.act 72,[act share 18 6 9 (.satisfied n),sent share,
    demandAt share,here share,disburse share k]⟩

theorem b863_shares :
    sound (shares 72 .seller) cut = true ∧
    mayAsk (shares 72 .seller) ⟨6,8⟩ .seller = false ∧
    mayAsk (shares 72 .seller) ⟨6,9⟩ .seller = true ∧
    duty (shares 72 .seller) ⟨8,2⟩ = some ⟨40,20,1,.right 72,100,.deliver⟩ ∧
    audit (shares 72 .seller) cut .protect = some (.out .seller) ∧
    finish (shares 72 .seller) cut = some .seller ∧
    audit (shares 72 .buyer) cut .recall = some (.out .buyer) ∧
    audit (shares 72 .buyer) cut .protect = none ∧
    observe (shares 73 .seller) cut = some (.out .seller) ∧
    audit (shares 73 .seller) cut .recall = none ∧
    finish (shares 73 .buyer) cut = some .buyer := by
  repeat' first | apply And.intro | rfl



def otherPaper : Plan :=
  {shares 73 .seller with file := promised (disable paper false) (.other 73),terms := .act 73}

def paperTitle : Plan :=
  {shares 72 .seller with tape :=
    [act share 18 6 9 (.title 72),here share,disburse share .seller]}

theorem wrong_terms :
    sound {shares 72 .seller with terms := .act 73} cut = false ∧
    sound {shares 73 .seller with terms := .act 73} cut = false ∧
    sound {cash .seller with terms := .sale {sale with land := 81}} cut = false ∧
    sound {cash .seller with terms := .act 80} cut = false ∧
    sound {cash .seller with file := promised proceeds .simple} cut = false ∧
    audit paperTitle cut .recall = none ∧
    audit otherPaper cut .protect = some (.out .seller) ∧
    finish otherPaper cut = some .seller := by
  repeat' first | apply And.intro | rfl

def replaceTitle (m : Move) (k : Payee) :=
  saleTape [act realty 18 6 9 m,sent realty,demandAt realty,here realty,disburse realty k]

theorem wrong_event :
    sound (replaceTitle (.title 81) .seller) cut = true ∧
    duty (replaceTitle (.title 81) .seller) ⟨8,2⟩ = none ∧
    observe (replaceTitle (.title 81) .seller) cut = some (.out .seller) ∧
    audit (replaceTitle (.title 81) .seller) cut .recall = none ∧
    audit (replaceTitle (.satisfied 80) .seller) cut .protect = none ∧
    finish (replaceTitle (.title 81) .buyer) cut = some .buyer ∧
    finish (replaceTitle (.satisfied 80) .buyer) cut = some .buyer := by
  repeat' first | apply And.intro | rfl

def lateTitle (pos : Nat) := act realty 18 8 pos (.title 80)
def beforeReturn :=
  saleTape [sent realty,demandAt realty,lateTitle 2,disburse realty .buyer]
def afterReturn :=
  saleTape [sent realty,demandAt realty,disburse realty .buyer,lateTitle 4]



theorem time_of_request :
    requests beforeReturn cut = [(5,⟨8,1⟩,false)] ∧
    ready beforeReturn ⟨8,1⟩ .protect .buyer = true ∧
    ready beforeReturn ⟨8,2⟩ .protect .buyer = false ∧
    duty beforeReturn ⟨8,2⟩ = some ⟨40,20,1,.money 1,100,.reserve⟩ ∧
    audit beforeReturn cut .recall = some (.out .buyer) ∧
    audit beforeReturn cut .protect = none ∧
    requests afterReturn ⟨8,4⟩ = [(5,⟨8,1⟩,false)] ∧
    finish afterReturn cut = some .buyer ∧
    audit afterReturn ⟨8,4⟩ .protect = some (.out .buyer) ∧
    finish afterReturn ⟨8,4⟩ = none ∧
    Returned.strict realty (tender realty) afterReturn.tape ⟨8,4⟩ sale false =
      some ⟨.refunded,100,false⟩ := by
  repeat' first | apply And.intro | rfl

def sellerFirst (pos : Nat) :=
  saleTape [act realty 6 8 1 .arrives,lateTitle pos,disburse realty .seller]
def missingArrival := saleTape [reg 80,disburse realty .seller]
def afterSale := saleTape [here realty,disburse realty .seller,lateTitle 4]
def afterLetter := saleTape [sent realty,disburse realty .buyer,act realty 5 8 4 (.request 4)]

theorem strict_time :
    audit (sellerFirst 2) cut .protect = some (.out .seller) ∧
    observe (sellerFirst 3) cut = none ∧
    observe (saleTape [sent realty,demandAt realty,lateTitle 1]) cut = none ∧
    observe (saleTape [sent realty,act realty 5 8 3 (.request 4),disburse realty .buyer]) cut = none ∧
    duty missingArrival ⟨8,2⟩ = some ⟨40,20,1,.money 1,100,.reserve⟩ ∧
    observe missingArrival cut = some (.out .seller) ∧
    audit missingArrival cut .recall = none ∧
    observe afterSale ⟨8,4⟩ = some (.out .seller) ∧
    audit afterSale ⟨8,4⟩ .recall = none ∧
    observe afterLetter ⟨8,4⟩ = some (.out .buyer) ∧
    audit afterLetter ⟨8,4⟩ .recall = none ∧
    observe (saleTape [demandAt realty,disburse realty .buyer]) cut = none := by
  repeat' first | apply And.intro | rfl

def disputed (k : Payee) (excluded : Bool) :=
  {saleTape (apartment 80 k) with terms := .sale (renounced excluded)}

theorem prior_exit :
    (disputed .seller false).ended cut = true ∧
    duty (disputed .seller false) ⟨8,2⟩ = none ∧
    observe (disputed .seller false) cut = some (.out .seller) ∧
    audit (disputed .seller false) cut .recall = none ∧
    audit (disputed .buyer false) cut .recall = some (.out .buyer) ∧
    finish (disputed .buyer false) cut = none ∧
    finish (disputed .seller true) cut = some .seller ∧
    finish {cash .seller with terms := .sale (renounced false)} cut = some .seller ∧
    finish {saleTape refunded with terms := .sale (renounced false)} cut = some .buyer := by
  repeat' first | apply And.intro | rfl

def asIf (a : Step) := saleTape [a,here realty,disburse realty .seller]
def wrongPay (o : Object) (n : Nat) :=
  saleTape [reg 80,here realty,act realty 7 8 3 (.paid .seller o n)]

theorem identity :
    observe (asIf {reg 80 with deal := 18}) cut = none ∧
    observe (asIf {reg 80 with what := {(reg 80).what with towards := 11}}) cut = none ∧
    observe (asIf {reg 80 with what := {(reg 80).what with account := 2}}) cut = none ∧
    observe (asIf {reg 80 with what := {(reg 80).what with debt := 8}}) cut = none ∧
    observe (asIf {reg 80 with uid := 6}) cut = none ∧
    observe (wrongPay (.money 2) 100) cut = none ∧
    observe (wrongPay (.money 1) 99) cut = none ∧
    observe {cash .buyer with deposit := {tender realty with accepted := false}} cut = none ∧
    observe {cash .buyer with file := {realty with office := ⟨42,.notary,false⟩}} cut = none ∧
    observe {cash .buyer with file := {realty with office := ⟨40,.court,true⟩}} cut = none ∧
    observe (saleTape [sent realty,act realty 5 8 1 (.request 15)]) cut = none := by
  repeat' first | apply And.intro | rfl

def twice (a b : Payee) := saleTape (cashBook a ++ [disburse realty b 4])

theorem both_orders :
    observe (twice .seller .buyer) cut = some (.out .seller) ∧
    observe (twice .buyer .seller) cut = some (.out .buyer) ∧
    evaluate (twice .seller .buyer) ⟨8,4⟩ .recall = none ∧
    evaluate (twice .buyer .seller) ⟨8,4⟩ .recall = none ∧
    evaluate (twice .seller .buyer) ⟨8,4⟩ .protect = none ∧
    evaluate (twice .buyer .seller) ⟨8,4⟩ .protect = none := by
  repeat' first | apply And.intro | rfl




theorem counterexamples :
    (¬∀ (x : Plan) (t : Moment), ready x t .protect .seller = true →
      observe x t = some (.out .seller)) ∧
    (¬∀ (x : Plan) (t : Moment), Facts x t → Received x t .buyer → Received x t .seller →
      finish x t = some .seller) ∧
    (¬∀ (x : Plan) (t : Moment), audit x t .protect = some (.out .buyer) →
      finish x t = some .buyer) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have bad := h (cash .seller) ⟨8,2⟩ rfl
    change some Phase.held = some (.out .seller) at bad
    cases bad
  · have bad := h missingArrival cut ((sound_iff ..).mp rfl)
      ⟨reg 80,List.mem_cons_self ..,rfl⟩
      ((seller_received missingArrival cut .seller rfl).mpr rfl)
    change (none : Option Payee) = some .seller at bad
    cases bad
  · have bad := h afterReturn ⟨8,4⟩ rfl
    change (none : Option Payee) = some .buyer at bad
    cases bad

end Dogma.Deposit.ExchangePlan.Tests
