import Dogma.DebtorCredit


set_option autoImplicit false
namespace Dogma.Overdue.Period.Discipline.Comparison.Trials
open PublicationFile (Papers Residence)
def bond : Bond := ⟨90,12,101,.agreement,41,52,.doAct,.money 8,10000⟩
def onset : Moment := ⟨4,8⟩
def seen : Moment := ⟨6,7⟩
def file : Book := ⟨⟨bond,.other 301,some 4,.yes,0,0,0⟩,[],6,none⟩
def proofOfDelay : GroundProof.Finding :=
  ⟨bond,102,⟨4,9⟩,some 4,⟨101,12,onset,.named 301 .yes⟩,none⟩
def story : Case := ⟨file,proofOfDelay,onset,4,seen⟩
def repay (p t n : Nat) : Item Delivery := ⟨108,12,⟨4,t⟩,⟨90,41,p,.money 8,n⟩⟩
def afterPayment (p t n : Nat) : Case :=
  {story with book:={file with payments:=[repay p t n]}}
def leftOf (n : Nat) := afterPayment 52 7 (10000-n)
def liable (_ : Nat) := Evidence.yes
def annual (_ : Nat) := 1
def atK : Residence := ⟨⟨52,.individual 21⟩,4,5,⟨5,1⟩,.yes⟩
def atD : Residence := ⟨⟨41,.individual 22⟩,4,5,⟨5,1⟩,.yes⟩
def retail (place r : Nat) : Publication := ⟨place,true,.retailDeposit,8,4,5,5,r⟩
def bank (place r : Nat) : Publication := {retail place r with product:=.privateLoan,issuer:=false}
def docs (h : Residence) (xs : List Publication) : Papers := ⟨h,⟨h.holder,xs,none⟩⟩
def table (loan : Nat) := [retail 21 700,retail 22 900,bank 21 loan,bank 22 1700]
def row (key pos qty : Nat) : Entry :=
  ⟨{bond with key:=key,units:=10},⟨2,10⟩,
    [⟨200+key,12,⟨2,pos⟩,⟨key,41,52,.money 8,qty⟩⟩]⟩
def groupOf (pos : Nat) : Sample :=
  ⟨21,8,⟨2,1⟩,⟨2,13⟩,⟨3,0⟩,.yes,[row 1 2 10,row 2 pos 10,row 3 9 9,row 4 11 10]⟩
def factor : Gauge := ⟨1,2,750,950,250,⟨3,1⟩,21,8⟩
def survey (loan : Nat) : Inquiry :=
  ⟨docs atK (table loan),.borrower,⟨atD,table loan,.yes⟩,groupOf 11,factor⟩
def mainChoice := survey 1100
def quote (c : Case) (i : Inquiry) (k : Nat) :=
  answers .quotation c liable i 1 annual k


def priorPay : Item Delivery := ⟨290,12,⟨2,2⟩,⟨90,41,52,.money 8,10000⟩⟩
def paidRow : Entry := ⟨bond,⟨2,10⟩,[priorPay]⟩
def doubleBook : Sample := {groupOf 11 with rows := [paidRow,row 2 11 10,row 3 9 9,row 4 11 10]}
def collision := {mainChoice with stats := doubleBook}
def foreign : Special := ⟨.agreement,{bond with key:=91},4,4,5,.yes,1200⟩
def withRule (s : Special) :=
  {mainChoice with papers := {mainChoice.papers with
    rates := {mainChoice.papers.rates with special := some s}}}
def credit (i : Inquiry) (k : Nat) := lending .quotation story liable i 1 annual k

theorem tape :
    quote story collision 200 = (some 700,some 900,some 1100,some 1300) ∧
    credit collision 200 = none ∧ credit collision 0 = some 1100 ∧
    credit mainChoice 200 = some 1300 ∧
    credit mainChoice 199 = none ∧
    quote story (withRule foreign) 200 = (some 700,none,none,none) ∧
    credit (withRule foreign) 200 = some 1300 ∧
    credit (withRule {foreign with debt := bond}) 200 = none ∧
    credit (withRule {foreign with debt := bond, justified := .unknown}) 0 = none ∧
    credit (withRule {foreign with debt := bond,first := 3,last := 3}) 0 = some 1100 := by
  repeat' first | apply And.intro | rfl

def unofficial := {retail 21 700 with issuer := false}
def market : Market := ⟨21,[unofficial],.yes⟩
def addressGap := {mainChoice with papers := docs atK [unofficial],site := .lender, deposits := ⟨{atK with accepted := .unknown},[unofficial],.yes⟩}
def illustration (m : Market) := deposit .quotation story liable addressGap m 1 annual
theorem missing_address :
    quote story addressGap 200 = (none,none,none,none) ∧
    illustration market = some 700 ∧
    illustration {market with code := 22} = none ∧
    illustration {market with approved := .unknown} = none ∧
    illustration {market with values := [unofficial,retail 21 701]} = none ∧
    illustration {market with values := [unofficial,retail 21 700]} = some 700 ∧
    illustration {market with values := [bank 21 700]} = none := by
  repeat' first | apply And.intro | rfl

def offer (r : Nat) : Opportunity := ⟨bond,41,8,⟨4,8⟩,4,⟨4,7⟩,10000,r,.yes,.yes⟩
def trial (o : Opportunity) :=
  report .quotation story liable mainChoice 1 annual o market 200
def compare (o : Opportunity) := stimulus .quotation story liable mainChoice 1 annual o
theorem cost_of_debt :
    trial (offer 400) = (some 700,some 1100,some 1300,some 700,some .yes,some (0,300)) ∧
    trial (offer 1700) = (some 700,some 1100,some 1300,some 700,some .yes,some (1000,0)) ∧
    compare (offer 700) = some (0,0) ∧
    trial {offer 400 with feasible := .no} =
      (some 700,some 1100,some 1300,some 700,some .no,none) ∧
    trial {offer 400 with feasible := .unknown} =
      (some 700,some 1100,some 1300,some 700,some .unknown,none) ∧
    trial {offer 400 with borrower := 52} =
      (some 700,some 1100,some 1300,some 700,none,none) := by
  repeat' first | apply And.intro | rfl

theorem exclusions :
    compare {offer 1700 with capacity := 9999} = none ∧
    compare {offer 1700 with currency := 9} = none ∧
    compare {offer 1700 with known := ⟨4,9⟩} = none ∧
    compare {offer 1700 with throughDay := 3} = none ∧
    compare {offer 1700 with reference := {bond with key := 91}} = none ∧
    compare {offer 1700 with comparable := .unknown} = none ∧
    compare {offer 1700 with feasible := .conflict} = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Overdue.Period.Discipline.Comparison.Trials
