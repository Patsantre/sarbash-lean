import Dogma.AccessoryTariffTransfer
import Dogma.DelayBenefitTests

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Dogma.Personal.Transfer.AccessoryTariff.Tests
open HistoryBenefits (Wire Material)
open HistoryBenefits.Delay (Earlier)
open HistoryBenefits.Delay.Tests (act debt broad delay event)
open Forfeit.Writing (Offer)




def received (n : Nat) (due := 10) : Wire :=
  let h := act n
  {h with
    cover:={h.cover with signed:=⟨1,0⟩}, debt:={h.debt with due:=due},
    demand:=⟨3,3⟩,cut:=⟨17,0⟩,receipt:={h.receipt with uid:=62,time:=⟨7,2⟩}}

def one : Item Delivery := ⟨61,11,⟨2,9⟩,⟨7,0,1,.money 1,1⟩⟩
def twice : Offer := {broad with subject:=[(debt,.any),(debt,.delay)]}


def numbers (h : Wire) (xs : Earlier) (cap := 10) :=
  (HistoryBenefits.Delay.calculate h xs (.written twice .yes) event
    ⟨⟨9,7,3⟩,cap,10,100000⟩).map fun (_,y) =>
    (y.share.right.held,y.share.right.successor.units,y.sale.interest.old,
      y.sale.interest.fresh,y.sale.toOld,y.sale.toNew,y.accrued)


def view (h : Wire) :=
  (HistoryBenefits.fromWire h (.written delay .yes)).map fun (w,s) =>
    (s.right.held,s.right.successor,s.right.terms,s.right.date,w.excessP,
      s.delay.map fun (x : Obligations.Penalty.Selected) =>
        (x.origin,x.tariff.scaledAt s.right.successor.units))


def step (n : Nat) := if n=0 then 0 else if n<8 then 7 else 13
def original : Clause :=
  ⟨48,debt,"За один случай просрочки по таблице на весь остаток. Общий предел 10. Доли пропорциональны.",
    [(0,0),(1,7),(2,7),(3,7),(4,7),(5,7),(6,7),(7,7),(8,13),(9,13),(10,13)],10,.proportional⟩
def objection (v : Evidence) : Plea :=
  ⟨⟨57,⟨2,0⟩⟩,debt,48,"Льготный период по приложению к договору",v⟩
def file (c := original) (v := Evidence.no) : File :=
  ⟨⟨⟨c,[objection v]⟩,c,⟨0,true⟩,⟨1,true⟩,⟨0,1⟩,.yes,40⟩,event⟩

def summary (h : Wire) (xs : Earlier := []) (d := file) (t := step) :=
  (run t h xs d).map fun a =>
    (a.right.successor.units,a.right.held,a.balance.excessP,a.decision)

theorem surety08 :
    numbers (received 6) []=[(4,6,4,6,4,6,720)] ∧
    numbers (received 7) []=[(3,7,3,7,3,7,840)] ∧
    summary (received 6)=some (6,4,0,.shares ⟨10,10,60,40⟩) ∧
    summary (received 7)=some (7,3,0,.shares ⟨10,10,70,30⟩) := by
  repeat' first | apply And.intro | rfl

theorem obtain75 :
    view (act 6)=some (4,{debt with creditor:=2,units:=6},(act 6).terms,⟨7,1⟩,0,some (.contract,720)) ∧
    view (act 3)=some (7,{debt with creditor:=2,units:=3},(act 6).terms,⟨7,1⟩,0,some (.contract,360)) ∧
    summary (act 6)=some (6,4,0,.shares ⟨10,10,60,40⟩) ∧
    summary (act 3)=some (3,7,0,.shares ⟨10,10,30,70⟩) := by
  repeat' first | apply And.intro | rfl

def actual : Report :=
  ⟨⟨⟨4,4⟩,0,0⟩,⟨4,{debt with creditor:=2,units:=6},⟨⟨3,1⟩,some 10,some 9⟩,⟨7,2⟩⟩,
    .expense (.surety debt 2) ⟨100,⟨62,11,⟨7,2⟩,⟨7,2,1,.money 1,6⟩⟩,6⟩,
    ⟨original,[objection .no]⟩,.shares ⟨10,10,60,40⟩⟩

theorem witness : run step (received 6) [] file=some actual := by rfl

theorem inhabited :
    Facts (received 6) [] ∧ Linked step (received 6) [] file (settlement (received 6))
      (content (received 6)) ∧
    Allowed step (received 6) [] file actual ∧
    actual.forSurety=({debt with creditor:=2,units:=6},file.old) ∧
    actual.forCreditor=some ({debt with units:=4},file.old) := by
  obtain ⟨f,l,_⟩ := (transfer_iff step (received 6) [] file actual.decision).mp ⟨actual,witness,rfl⟩
  exact ⟨f,l,(run_iff ..).mp witness,rfl,rfl⟩

theorem optionalSale :
    let h := received 6
    let f := (HistoryBenefits.book h actual.balance).payment
    (Cession.change f.primary (entry f) h.cut true).map Comparison.effect=some actual.right ∧
    (Cession.change f.primary (Comparison.bargain f 205 true true) h.cut true).map
      Comparison.effect=some actual.right ∧
    Cession.change f.primary (Comparison.bargain f 205 false true) h.cut true=none ∧
    Cession.change f.primary (Comparison.bargain f 205 true false) h.cut true=none ∧
    run step h [] file=some actual := by
  repeat' first | apply And.intro | rfl

theorem balances :
    numbers (received 6 9) [one] 9=[(3,6,3,6,3,6,720)] ∧
    summary (received 6 9) [one]=some (6,3,0,.shares ⟨10,9,60,30⟩) ∧
    summary (received 6 9) []=none ∧
    summary (received 6 9) [{one with uid:=62}]=none ∧
    summary (received 6 9) [{one with uid:=40}]=none ∧
    summary (received 9 9) [one]=some (9,0,0,.shares ⟨10,9,90,0⟩) ∧
    summary (received 10 9) [one]=some (9,0,1,.shares ⟨10,9,90,0⟩) ∧
    summary (act 10)=some (10,0,0,.shares ⟨10,10,100,0⟩) ∧
    ((run step (act 10) [] file).map Report.forCreditor)=some none ∧
    summary (act 0)=none := by
  repeat' first | apply And.intro | rfl

def early (n : Nat) := {one with what:={one.what with units:=n}}
theorem stepBoundary :
    summary (received 6 7) [early 3]=some (6,1,0,.shares ⟨7,7,42,7⟩) ∧
    summary (received 6 8) [early 2]=some (6,2,0,.shares ⟨10,8,60,20⟩) ∧
    summary (received 6 9) [early 2]=none ∧
    summary (received 6) [] (file {original with
      cap:=5,words:="За один случай по таблице на весь остаток. Предел 5. Доли пропорциональны."})=
        some (6,4,0,.shares ⟨5,10,30,20⟩) := by
  repeat' first | apply And.intro | rfl

def indivisible := file {original with
  division:=.indivisible,words:="Единая неделимая выгода по таблице. Предел 10."}
def debated := file {original with
  division:=.unsettled,words:="За один случай по таблице. Общий предел 10."}
def branch (d : File) :=
  (run step (received 6) [] d).map fun a =>
    (a.right,a.forSurety.2,a.forCreditor.map Prod.snd,a.decision)

theorem forks :
    branch indivisible=some (actual.right,indivisible.old,some indivisible.old,.indivisible) ∧
    branch debated=some (actual.right,debated.old,some debated.old,.disputed) ∧
    branch {file with operative:=.unknown}=some (actual.right,file.old,some file.old,.disputed) ∧
    branch {file with operative:=.conflict}=some (actual.right,file.old,some file.old,.disputed) ∧
    branch {file with operative:=.no}=some (actual.right,file.old,some file.old,.inactive) ∧
    branch (file original .yes)=some
      (actual.right,(file original .yes).old,some (file original .yes).old,.shares ⟨0,10,0,0⟩) ∧
    branch (file original .conflict)=some
      (actual.right,(file original .conflict).old,some (file original .conflict).old,.disputed) := by
  repeat' first | apply And.intro | rfl

def relief (e : Evidence) := {file with incident:={event with wrongful:=⟨⟨9,0⟩,e⟩}}
def badDebt := {debt with source:=28}
def foreign := {original with debt:=badDebt}
def redirect (n : Nat) : Wire :=
  let h := act 6
  {h with receipt:={h.receipt with what:={h.receipt.what with forKey:=n}}}

theorem gates :
    summary (act 6) [] (relief .no)=some (6,4,0,.shares ⟨0,10,0,0⟩) ∧
    summary (act 6) [] (relief .unknown)=some (6,4,0,.disputed) ∧
    summary (act 6) [] {file with incident:={event with breach:={event.breach with event:=⟨7,1⟩}}}=none ∧
    summary (act 6) [] {file with incident:={event with breach:={event.breach with debt:=badDebt}}}=none ∧
    summary (redirect 7)=none ∧
    summary (act 6) [] {file with creditor:=⟨2,true⟩}=none ∧
    summary (act 6) [] {file with debtor:=⟨0,false⟩}=none ∧
    summary (act 6) [] {file with copy:={original with words:="Два самостоятельных лимита"}}=none ∧
    summary (act 6) [] (file foreign)=none ∧
    summary (act 6) [] {file with old:={file.old with pleas:=[{objection .no with clause:=49}]}}=none ∧
    summary (act 6) [] {file with old:={file.old with pleas:=[objection .yes,objection .no]}}=none ∧
    summary (act 6) [] {file with callId:=55}=none := by
  repeat' first | apply And.intro | rfl



def altered (i n : Nat) := if n=i then step n+1 else step n

theorem forged :
    verify step 10 original.rows=true ∧
    altered 3 10=step 10 ∧
    summary (received 6) [] file (altered 3)=none ∧
    summary (received 6) [] file (altered 10)=none ∧
    summary (received 6) [] file (altered 11)=summary (received 6) ∧
    summary (received 6) [] (file {original with rows:=(9,12)::original.rows})=none ∧
    summary (received 6) [] (file {original with rows:=original.rows.drop 1})=none := by
  repeat' first | apply And.intro | rfl



theorem attacks :
    step 6+step 4=14 ∧ step 10=13 ∧
    ¬ Allowed step (received 6) [] file {actual with decision:=.shares ⟨14,10,70,70⟩} ∧
    ¬ Allowed step (received 6) [] file {actual with decision:=.shares ⟨10,10,100,0⟩} ∧
    ¬ Allowed step (received 6) [] file {actual with original:={file.old with pleas:=[]}} := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · intro bad
    have lim := singleLimit ((run_iff ..).mpr bad) (s:=⟨14,10,70,70⟩) rfl
    have f : 14≤10 := lim.2.2.2.2.2.1
    omega
  · intro bad
    have e := congrArg Report.decision (unique inhabited.2.2.1 bad)
    exact absurd e (by decide)
  · intro bad
    have e := congrArg (fun a : Report => a.original.pleas) (unique inhabited.2.2.1 bad)
    exact absurd e (by decide)


theorem atPayment :
    let h := {received 6 with cut:=⟨7,2⟩}
    carry step h [] file.toDossier=
      some ⟨actual.balance,actual.right,actual.cause,file.old,.yes⟩ ∧
    carry step h [] indivisible.toDossier=
      some ⟨actual.balance,actual.right,actual.cause,indivisible.old,.yes⟩ ∧
    carry step h [] {file.toDossier with operative:=.unknown}=
      some ⟨actual.balance,actual.right,actual.cause,file.old,.unknown⟩ ∧
    run step h [] file=none ∧
    carry step {h with cut:=⟨7,1⟩} [] file.toDossier=none := by
  repeat' first | apply And.intro | rfl

theorem bothPositive :
    ∃ s, actual.decision=.shares s ∧ 0<s.surety ∧ 0<s.creditor := by
  apply (positive_iff witness).mpr
  refine ⟨by decide,rfl,rfl,⟨rfl,?_⟩,by decide,by decide⟩
  intro p m
  change p ∈ [objection .no] at m
  simp at m
  subst p
  rfl

end Dogma.Personal.Transfer.AccessoryTariff.Tests
