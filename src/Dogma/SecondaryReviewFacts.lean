import Dogma.SecondaryReviewBothWays
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.SecondLook
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)


namespace Trials
open Dogma Dogma.Repeat Dogma.Repeat.Immediate


def pay (id fromP toP n : Nat) (forP := 2) : Life.Event := ⟨id,17,1,id,.paid fromP toP forP n⟩
def demand (n : Nat) (src := 20) (pos := 30) : Integrated.Document :=
  ⟨1000+pos,⟨src,1,pos,4,2,n⟩⟩
def debit (n : Nat) (src := 20) (route := Path.repeatRegress) : Model.Recourse :=
  ⟨n,src,route⟩
def back (n : Nat) (src := 20) (close := 50) (pos := 70) : DerivedReturn.Payout :=
  ⟨pos,17,1,pos,src,close,1,2,n⟩
def build (es : List Life.Event) (ms : List Model.Recourse := [])
    (ds : List Integrated.Document := []) (rs : List DerivedReturn.Payout := [])
    (a : Option Bool := some true) (b : Option Bool := some true) (principal := 100)
    (told : Option Bool := some false) (knows : Option Bool := some false)
    (security : Option Bool := some true) (cover := principal) : Integrated.Request :=
  let tags := {Revision.Comparison.rules with reimbursements := ms}
  let story : Model.Input := ⟨⟨⟨17,1,2,3,4,principal,true⟩,1,
    (⟨1,17,1,1,.opened⟩ :: ⟨2,17,1,2,.security 2 cover false⟩ :: es)⟩,some 1,tags⟩
  let facts : E.Facts := ⟨fun j => some ⟨1,0,{refund:=if j=20 then a else b, surety:=security}⟩,
    fun _ _ => some ⟨1,0,⟨some 1,some true⟩⟩⟩
  ⟨⟨story,facts,fun _ => some ⟨1,0,⟨told,knows⟩⟩,{},[]⟩,ds,rs⟩
def docOffer (i : Integrated.Request) (p := Path.repeatRegress) :=
  {i with base:={i.base with offers:=[⟨20,.excess,p⟩]}}
def msg (send get : Nat) (prompt := Dogma.Evidence.no) (sender := 2) (addressee := 4) :
    Immediate.Message :=
  ⟨10,17,sender,addressee,⟨⟨1,send⟩,.no⟩,some ⟨⟨1,get⟩,prompt⟩⟩
def packet (ms : List Immediate.Message) (cut := 90) : Packet :=
  ⟨⟨1,cut⟩,⟨.yes,.yes⟩,⟨.yes,.yes⟩,ms⟩
def letters := packet [msg 13 28,msg 15 27]
def askQ (mode := FilingReview.Reading.receipt1238) (test := Repeat.Test.literal)
    (el := ElectionRule.fullDocument) (basis := SeriesLink.Basis.both)
    (tr := Trigger.delivery) (unit := Pair.Unit.each) (ids : List Nat := [20])
    (avoidable := Dogma.Evidence.yes) (denied := false) : Question :=
  ⟨10,ids.map fun j => ⟨j,avoidable,denied⟩,⟨⟨tr,test⟩,el,mode⟩,unit,basis⟩
def one := [pay 10 2 1 100,pay 20 4 1 100]
def reg := [pay 40 2 4 40,pay 50 2 4 60]
def regIDs := [debit 40,debit 50]
def noneYet (a : Option Bool) := build one (a:=a)
def fileOnly (n : Nat) (a : Option Bool) := build one [] [demand n] [] a
def forty (a : Option Bool) := build (one ++ [pay 40 2 4 40]) [debit 40] [demand 100] [] a
def hundred (a : Option Bool) (rs : List DerivedReturn.Payout := []) :=
  build (one ++ reg) regIDs [demand 100] rs a
def held := hundred (some false)
def plain := hundred (some true)


def twoCosts (a : Option Bool) (b : Option Bool) (r : List DerivedReturn.Payout)
    (ms := regIDs ++ [debit 55 25]) :=
  build ([pay 10 2 1 160,pay 20 4 1 100,pay 25 4 1 60] ++ reg ++ [pay 55 2 4 60])
    ms [demand 100,demand 60 25 32] r a b 160
def mix := twoCosts (some false) (some true) [back 17 25 55]
def mixQ := askQ (ids:=[20,25])
def inPart (a : Option Bool) :=
  build ([pay 10 2 1 110,pay 20 4 1 100]++reg++[pay 58 1 2 5])
    (regIDs++[debit 58 10 .refund]) [demand 100] [] a
def priorCost (a sec : Option Bool) :=
  build ([pay 5 4 1 10,pay 10 2 1 100,pay 20 4 1 100]++reg++[pay 58 2 4 10])
    (regIDs++[debit 58 5 .suretyRight]) [demand 100] [] a (principal:=110) (security:=sec)
def firstClaim := noneYet (some true)
def demandQ := askQ .filing1239
def partFile := fileOnly 40 (some true)
def noFile := build (one++reg) regIDs
def paidWithPart := build (one++reg) regIDs [demand 40]
def bothFiles := build (one++reg) regIDs [demand 40,demand 60 20 32]
def issue : PlanCheck.Issue := ⟨58,5,.suretyRight,10,.excluded⟩
def otherFault (a : Bool) := priorCost (some a) (some false)

def notes (i : Integrated.Request) (q := demandQ) :=
  (report .separate i letters q).bind fun t => t.2.2.2.toOption.bind fun y =>
    y.toOption.map fun ts => ts.map fun a => a.2.toOption.map fun rs =>
      rs.map fun z => z.2.map fun b =>
        ((b.papers.map Integrated.Entry.document), b.detail.fullForm,b.detail.received.fromDebtor,
          b.detail.selected,b.detail.effect)
def docs (i : Integrated.Request) :=
  (report .separate i letters demandQ).map fun x => x.2.2.1.map Integrated.Entry.document
def issues (i : Integrated.Request) :=
  (report .separate i letters askQ).bind fun r => match r.2.2.2 with
    | .error es => some es
    | .ok _ => some []
def early (i : Integrated.Request) :=
  match (study .separate i letters askQ).1 with
  | .error (.history (.primary (.recovery n (.condition w)))) => some (n,w)
  | _ => none
def original (i : Integrated.Request) :=
  match (study .separate i letters askQ).1 with
  | .error (.checks _ r) => some r.planIssues
  | _ => none
def samePay (ds : List Integrated.Document) (a : Option Bool) := build (one++reg) regIDs ds [] a
def checked (ds : List Integrated.Document) (full : Bool) (n : Nat) (p : Option Path)
    (c : Consequence) := some [some [[(ds,full,n,p,c)]]]
end Trials
end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.SecondLook
