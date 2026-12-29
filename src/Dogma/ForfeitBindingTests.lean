import Dogma.ForfeitBinding
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 12500000
namespace Dogma.Forfeit.Law.File.Single
open Redress.Fault.Trials (day file no)
open Writing.Trials (sale loan office)
open Forfeit.Trials (bought taxi paidAt money)
open Law.Trials (clause act)

def due (b : Bond) : Redress.Delay.Calendar := ⟨b,day 0,[],[]⟩
def forGoods (b : Bond) (h := day 4) : Page :=
  let f := bought.file
  let p := {bought with base:=1,file:={f with breach:=⟨b,h,.missing⟩}}
  ⟨.author,⟨none,some office,.established,day 0,none,1⟩,due b,p,day 7⟩

def selected (x : Page) := (menu x).map (fun k => amounts x k)
def borrow (x y : Page) := (menu x).map (fun k => amounts y k)
def saleSheet := forGoods sale
def loanSheet := forGoods loan

def later :=
  let x := forGoods sale ⟨4,1⟩
  {x with incident:={x.incident with file:={x.incident.file with wrongful:=⟨⟨4,1⟩,.yes⟩}}}

theorem substituted :
    selected saleSheet=[[50000]] ∧ selected loanSheet=[] ∧
    borrow saleSheet loanSheet=[[]] ∧
    borrow saleSheet (forGoods sale ⟨4,1⟩)=[[]] ∧
    selected (forGoods sale ⟨4,1⟩)=[[]] ∧
    selected later=[[50000]] ∧ borrow saleSheet later=[[]] ∧
    borrow saleSheet {saleSheet with asOf:=day 8}=[[]] ∧
    (menu saleSheet).map (fun k => amounts loanSheet
      {k with page:=loanSheet,title:={k.title with obligation:=loan}})=[[]] ∧
    selected {saleSheet with calendar:=due loan}=[] ∧
    selected {saleSheet with papers:={saleSheet.papers with untilDay:=some (day 4)}}=[] := by
  repeat' first | apply And.intro | rfl

def agreement (b : Bond) : Terms :=
  ⟨none,some {office with subject:=[(b,.delay)],tariff:=clause 100},.established,day 0,none,1⟩
def invoice (p : Day) (t := 7) : Page :=
  ⟨.author,agreement (money 1000),due (money 1000),p,day t⟩
def lateReview := {taxi true with file:={(taxi true).file with close:=some (day 8)}}
def other :=
  let f := (taxi true).file
  {taxi true with file:={f with breach:={f.breach with debt:={money 1000 with debtor:=99,key:=999}}}}

theorem method :
    selected (invoice (taxi true))=[[100000]] ∧
    menu (invoice {taxi true with base:=2000})=[] ∧
    menu (invoice other)=[] ∧ menu (invoice (taxi true) 3)=[] ∧
    selected (invoice lateReview)=[[0,100000]] ∧
    selected (invoice lateReview 8)=[[100000]] ∧
    selected (invoice (taxi false) 4)=[[0,100000]] ∧
    selected (invoice (taxi false) 6)=[[0]] ∧
    (invoice (taxi false) 6).calendar.debt.units=1000 := by
  repeat' first | apply And.intro | rfl

def byTime (h : Moment) (n : Nat) : Page :=
  let f := file false no no 6
  let p := Day.mk {f with breach:=⟨money 10,day 2,.missing⟩} n true
  ⟨.author,agreement (money 10),paidAt h false,p,day 7⟩

theorem clock :
    selected (byTime (day 2) 6)=[[600]] ∧
    selected (byTime ⟨2,1⟩ 10)=[[1000]] ∧
    selected (byTime (day 2) 10)=[] ∧ selected (byTime ⟨2,1⟩ 6)=[] ∧
    selected {byTime (day 2) 6 with calendar:={paidAt (day 2) false with
      stops:=[(⟨6,11⟩,day 2)]}}=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Law.File.Single
