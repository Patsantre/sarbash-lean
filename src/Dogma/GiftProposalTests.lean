import Dogma.GiftProposalAmount
import Dogma.GrossGiftTests
import Dogma.RegressLimitTests
import Dogma.PublicPriority
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 49000
namespace Dogma.Repeat.GiftProposal.Tests
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open GiftLedger.Separated
open Inbox.Bases.SecondLook.Trials (pay demand build packet askQ docOffer back debit)
open GiftLedger.Separated.Tests (sent one surplus bothDirect apart)
open Gross.Cases (cash afterFull)
open ReimbursementCost (actual)
open Inbox.Only.Cases (piece)
abbrev V := FilingReview.Reading

def propose (i : GiftLedger.Separated.Input) (p := Path.repeatRegress) : Case :=
  ⟨{i with file:={i.file with prior:=docOffer i.file.prior p}},apart,none⟩
def personal := one (surplus 35 .receipt1238 bothDirect [sent 20 45 35,sent 22 52 7 50])
def single (paid : Nat) (paper := 65) (ps : List DerivedReturn.Payout := [])
    (v : V := .receipt1238) (offer := true) (key : Option Nat := none)
    (status : Option Bool := some true) (amount := 65) : Case :=
  let q := build [pay 10 2 1 amount,pay 20 4 1 amount] []
    (if paper=0 then [] else [demand paper]) ps status (principal:=amount)
  let b : ReimbursementCost.Book :=
    ⟨[⟨91,⟨1,31⟩,2,2,amount⟩],[],[],if paid=0 then [] else
      [⟨1,ReimbursementCost.Tests.wire 40 paid 20 2,91,none⟩]⟩
  ⟨one ⟨if offer then docOffer q else q,b,packet [],askQ v⟩,{},key⟩
def full := single 65 65 [back 65 20 40 60]
def shorter := single 0 64 [] .filing1239 true (some 1030)
def keep60 : Ground := some ⟨20,60⟩
def cut (c : Case) (h : Ground := none) :=
  (GiftProposal.read c h).conditional.map fun a =>
    (a.own.map (fun x => (x.source,x.surplus,x.refunded,x.remaining)),a.result.items.map fun x =>
      (x.event.source,x.event.elected,x.event.received,outstanding x,x.event.regained,x.event.decision))
def reg := some Path.repeatRegress
def direct (c : Case) (h : Ground := none) :=
  (GiftProposal.read c h).direct.map fun a => a.result.items.map (·.event.decision)
def way (c : Case) :=
  ((GiftProposal.read c).original.raw.toOption).map fun z =>
    (z.answer.choice 20,(z.routes 20 .excess).proposed,(z.routes 20 .excess).payments,
      (z.routes 20 .excess).paid)

def noOffer := single 65 65 [back 65 20 40 60] .receipt1238 false
def r60 := single 65 65 [back 60 20 40 60]
def early := single 0 64 [back 3 20 999 31] .filing1239 true (some 1030)
def reserve (c : Case) :=
  let ns := c.input.file.prior.payouts.map (fun r => (⟨r,.document 1030⟩ : ReturnBeforeExpense.Note))
  {c with input:={c.input with mode:=.reserved,notes:=ns}}

def figures (n : Nat) :=
  [([(10,35,35,0)],[(20,reg,40,0,35,Outcome.due 2 1 40 5),
                     (22,reg,n,60-n,7,Outcome.due 2 1 60 53)])]
def changeOffers (c : Case) (os : List ProposalCheck.Offer) : Case :=
  let i := c.input
  let d := i.file
  {c with input:={i with file:={d with prior:={d.prior with base:={d.prior.base with offers:=os}}}}}
def both := changeOffers (propose cash) [⟨20,.excess,.repeatRegress⟩,⟨22,.excess,.repeatRegress⟩]
def at22 (n : Nat) := {piece n with origin:=22}
def late (t : Nat) (v : V := .receipt1238) : Case :=
  let p := {sent 22 56 7 54 with order:=t}
  let b := {Gross.Cases.enlarged with rows:=GiftLedger.Separated.Tests.mixB.rows ++
      [⟨1,ReimbursementCost.Tests.wire 54 60 22 2,93,none⟩]}
  let d := surplus 35 v b [sent 20 45 35,p] cash.file.prior.documents
  propose ⟨d,if t < 54 then [⟨p,.document 1024⟩] else [],.settled,.single⟩

def twoPools : Integrated.Request :=
  let q := Dogma.Secondary.Public.bothPaid true
  {q with base:={q.base with offers:=[⟨3,.credited,.suretyRight⟩,⟨3,.excess,.refund⟩]}}
def split := (Integrated.evaluate twoPools strict).toOption.map fun z =>
  (z.routes 3 .credited,z.routes 3 .excess)


theorem samePayment :
    actual full.input.file=docOffer (build [pay 10 2 1 65,pay 20 4 1 65,pay 40 2 4 65]
      [debit 40] [demand 65] [back 65 20 40 60] (principal:=65)) ∧
    actual full.input.file=replaceOffers (actual noOffer.input.file) [⟨20,.excess,.repeatRegress⟩] ∧
    way noOffer=some (reg,[],[debit 40],65) ∧
    way full=some (reg,[.repeatRegress],[debit 40],65) ∧
    (GiftProposal.read full).original.events=(GiftProposal.read noOffer).original.events ∧
    cut full=cut noOffer ∧ direct full=[[.due 2 1 65 0]] ∧
    cut full=[([] ,[(20,reg,65,0,65,.due 2 1 65 0)])] ∧
    way (single 0 0)=some (reg,[.repeatRegress],[],0) ∧
    cut (single 0 0)=[([],[(20,reg,0,65,0,.pending)])] := by
  repeat' first | apply And.intro | rfl

theorem twoReturns :
    cut (propose afterFull)=figures 60 ∧ cut (propose cash)=figures 0 ∧
    cut ⟨afterFull,apart,none⟩=figures 60 ∧ cut ⟨cash,apart,none⟩=figures 0 ∧
    cut both=figures 0 ∧
    (GiftProposal.read (propose cash)).original.conditional=[] ∧
    (GiftProposal.read (propose cash)).original.events.map Life.Event.id=
      [1,2,10,20,22,28,40,45,50,52] ∧
    direct (propose cash)=[] ∧
    direct (propose personal)=[[.due 2 1 40 5,.due 2 1 60 53]] ∧
    permits both none [piece 2,piece 3,at22 53]=true ∧
    permits both none [piece 2,piece 4,at22 52]=false ∧
    permits both none [piece 5,at22 27,at22 27]=false := by
  repeat' first | apply And.intro | rfl

theorem differentObject :
    cut (single 0 64 [] .filing1239 false)=[([],[(20,none,0,65,0,.unchosen)])] ∧
    cut (single 0 64 [] .filing1239 false (some 1030))=[([],[(20,reg,0,65,0,.due 2 1 64 64)])] ∧
    cut (single 65 64 [] .filing1239 false)=[([],[(20,reg,65,0,0,.partialFiling)])] ∧
    cut {shorter with paper:=none}=[([],[(20,reg,0,65,0,.partialFiling)])] ∧
    cut shorter=[([],[(20,reg,0,65,0,.due 2 1 64 64)])] ∧
    direct (single 65 64 [] .filing1239 true (some 1030))=[[.due 2 1 64 64]] ∧
    direct (single 65 64 [] .receipt1238 true (some 1030))=[[.due 2 1 65 65]] ∧
    permits shorter none [piece 64]=true ∧ permits shorter none [piece 65]=false ∧
    cut (reserve early)=[([],[(20,reg,0,65,3,.due 2 1 64 61)])] := by
  repeat' first | apply And.intro | rfl

theorem titleAndCash :
    cut (single 65) keep60=[([],[(20,reg,65,0,0,.due 2 1 5 5)])] ∧
    cut r60=[([],[(20,reg,65,0,60,.due 2 1 65 5)])] ∧
    cut (single 64) keep60=[([],[(20,reg,64,1,0,.partialReceipt 64 65)])] ∧
    cut (single 0) keep60=[([],[(20,reg,0,65,0,.pending)])] ∧
    cut shorter keep60=[([],[(20,reg,0,65,0,.due 2 1 5 5)])] ∧
    cut (reserve early) keep60=[([],[(20,reg,0,65,3,.due 2 1 5 2)])] ∧
    permits (single 65) keep60 [piece 2,piece 3]=true ∧
    permits (single 65) keep60 [piece 3,piece 3]=false ∧
    cut (single 65 65 [back 6 20 40 60]) keep60=[] := by
  repeat' first | apply And.intro | rfl


theorem twoPoolsPaid :
    split=some (⟨[.suretyRight],[⟨4,3,.suretyRight⟩],1⟩,
      ⟨[.refund],[⟨5,3,.refund⟩],1⟩) := by rfl

theorem falsify :
    cut (propose afterFull .refund)=[] ∧ cut (propose cash .refund)=[] ∧
    cut (changeOffers shorter [⟨20,.excess,.refund⟩])=[] ∧
    cut (changeOffers full [⟨20,.credited,.repeatRegress⟩])=[] ∧
    cut (changeOffers full [⟨21,.excess,.repeatRegress⟩])=[] ∧
    cut (propose {cash with mode:=.settled})=[] ∧
    cut (late 53)=[] ∧ cut (late 54)=[] ∧ cut (late 55)=figures 60 ∧
    cut (late 53 .filing1239)=figures 60 := by
  repeat' first | apply And.intro | rfl



theorem probe1 : (cut {shorter with paper:=some 1029}) = [] := by rfl
theorem probe2 : (cut {both with facts:={}}) = [] := by rfl
theorem probe3 : (cut (changeOffers full [⟨20,.excess,.repeatRegress⟩,⟨20,.excess,.repeatRegress⟩])) = [] := by rfl
theorem probe4 : (cut (propose (Gross.Cases.cashCase 52 50))) = [] := by rfl
theorem probe5 : (cut (propose (Gross.Cases.cashCase 52 53))) = [] := by rfl
theorem probe6 : (cut (propose (Gross.Cases.cashCase 52 51 .receipt1238))) = [] := by rfl
theorem probe7 : (cut (single 65 65 [back 66 20 40 60])) = [] := by rfl
theorem probe8 : (cut (single 65) (some ⟨22,60⟩)) = [] := by rfl
theorem probe9 : (cut (single 65) (some ⟨20,66⟩)) = [] := by rfl
theorem probe10 : (cut (single 65 (status:=some false)) keep60) = [] := by rfl
theorem probe11 : (cut (single 65 (status:=none)) keep60) = [] := by rfl
theorem probe12 : cut (single 65 71 (amount:=71)) keep60 = [([],[(20,reg,65,6,0,.partialReceipt 65 71)])] := by rfl
theorem probe13 : direct (single 71 71 (amount:=71)) keep60 = [[.due 2 1 11 11]] := by rfl
theorem probe14 : direct (single 65 65 [back 5 20 40 60]) keep60 = [[.due 2 1 5 0]] := by rfl
theorem probe15 : permits both none [{piece 1 with against:=4}] = false := by rfl
theorem probe16 : permits both none [{piece 1 with what:=.substituteLosses}] = false := by rfl
theorem probe17 : permits both none [{piece 1 with origin:=10}] = false := by rfl
theorem probe18 : permits both none [piece 5,at22 54] = false := by rfl
theorem probe19 : permits (single 0) keep60 [piece 1] = false := by rfl
theorem probe20 : permits (single 64) keep60 [piece 1] = false := by rfl


open ReturnBeforeExpense.Installments.Tests (answer paid34 atFiling byR byA)
theorem probe21 : answer paid34 byR = [] := by rfl
theorem probe22 : answer atFiling byA = [.due 22 11 100 66] := by rfl

end Dogma.Repeat.GiftProposal.Tests
