import Dogma.Rate2016
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.Overdue.Trials
open Redress
open Interest (Schedule)
def debt : Bond := ⟨2,1,1,.agreement,4,5,.doAct,.money 9,10000⟩
def delay : Basis := ⟨debt,.retention,some 3,.yes,0,0,0⟩
def remittance (recipient day pos value : Nat) : Item Delivery :=
  ⟨17,1,⟨day,pos⟩,⟨2,4,recipient,.money 9,value⟩⟩
def pay (x : Nat) := remittance 5 3 12 x
def file (x : Nat) : Book := ⟨delay,if x=0 then [] else [pay x],10,none⟩
def home : Forum := ⟨5,.individual 7⟩
def rate (p d f k n : Nat) : Publication := ⟨p,true,.retailDeposit,9,d,f,k,n⟩
def first := rate 7 1 1 1 700
def second := rate 7 2 2 2 750
def third := rate 7 3 3 3 800
def list := [first,second,third,rate 4 1 3 3 500,
  {first with product:=.businessDeposit,rate:=1300},{first with issuer:=false,rate:=900},
  {first with product:=.privateLoan,rate:=1100}]
def every (n : Nat) : Schedule := fun _ => some n
def book := published debt home .book 3 list
def cycles (r : Schedule) := price (every 10000) r 1 3 2 (fun _ => 2)
def terms : Special := ⟨.agreement,debt,2,2,2,.yes,1200⟩
def apply (x) := cycles (selection debt 3 (some x) book)
def mixed (s : Nat) := price (every 10000) (every 10000) 1 2 s (fun d => if d=1 then 365 else 366)
def equalMarket (p : Nat) := price (every 10000)
  (published debt ⟨5,.individual p⟩ .book 2 [rate 7 1 1 1 600,rate 7 2 2 2 800,rate 4 1 2 1 500])
  1 2 2 (fun _ => 2)
theorem periods :
    equalMarket 7=some 700 ∧ equalMarket 4=some 500 ∧
    cycles book=some 1125 ∧ cycles (every 800)=some 1200 ∧
    cycles (published debt ⟨5,.company 7⟩ .book 3 list)=some 1125 ∧
    cycles (published debt ⟨4,.individual 4⟩ .book 3 list)=none ∧
    cycles (published debt home .book 2 list)=none ∧
    cycles (published debt home .book 3 [first,third])=none ∧
    cycles (published debt home .book 3 (rate 7 2 2 2 800::list))=none ∧
    published debt home (.byCredit 200) 3 list 1=some 1300 ∧
    apply terms=some 1350 ∧ apply {terms with source:=.law}=some 1350 ∧
    apply {terms with source:=.act}=some 1125 ∧
    apply {terms with justified:=.unknown}=none ∧
    apply {terms with justified:=.no}=some 1125 ∧ mixed (365*366)=some 55 ∧ mixed 365=none := by decide

def key : Publication := {rate 0 2 10 2 36500 with product:=.key}
def historical := published debt home .historicalTest 10 [key]
def responsible (_ : Nat) := Evidence.yes
def daily (x : Nat) := capital .quotation (file x) responsible
def gross (x : Nat) := price (daily x) historical 3 2 365 (fun _ => 365)
def amount (v l) := price (capital v l responsible) historical 3 3 365 (fun _ => 365)

theorem principal :
    begins .presumed delay=some 3 ∧ begins .possession delay=none ∧
    begins .possession {delay with cash:=10000}=some 3 ∧
    begins .presumed {delay with cause:=.evasion}=some 3 ∧
    begins .presumed {delay with cause:=.saved,first:=none}=none ∧
    begins .presumed {delay with cause:=.received,first:=some 7}=some 7 ∧
    begins .presumed {delay with cause:=.other 8}=some 3 ∧
    begins .presumed {delay with debt:={debt with object:=.thing 9}}=none ∧
    daily 5000 2=some 0 ∧ daily 5000 3=some 10000 ∧ daily 5000 4=some 5000 ∧
    gross 0=some 200 ∧ gross 5000=some 150 ∧ gross 10000=some 100 ∧
    amount .quotation {file 0 with payments:=[remittance 4 3 12 10000]}=some 300 ∧
    amount .quotation {file 0 with payments:=[pay 10000,pay 10000]}=none ∧
    amount .quotation {file 0 with limit:=some ⟨.act,3⟩}=some 100 ∧
    amount .explanation {file 0 with limit:=some ⟨.act,3⟩}=some 300 ∧
    amount .quotation {file 0 with limit:=some ⟨.law,4⟩}=some 200 ∧
    amount .quotation {file 10000 with limit:=some ⟨.agreement,9⟩}=some 100 ∧
    price (daily 0) (published debt home .book 10 [key]) 3 2 365 (fun _ => 365)=none := by decide

theorem oldBasis (x : Nat) : daily x 3=some 10000 ∧ daily x 4=some (10000-x) := by
  by_cases e : x=0
  · subst x; decide
  have a : (decide (0<x))=true := decide_eq_true (by omega)
  simp [daily,capital,file,e,begins,delay,available,Foreign.money,debt,Trace.ordered,
    active,shortened,openAmount,delivered,firstDay,pay,remittance,volume,Bond.direct,
    Moment.through,Moment.earlier,Option.any,responsible,a]
  exact Eq.symm

def protection : Delay.Calendar :=
  ⟨debt,⟨2,18⟩,[],[⟨debt,⟨0,10000⟩,⟨3,0⟩,⟨4,0⟩,true,false⟩]⟩
def assessment (d : Nat) := Evidence.ofOption (some (ForcedUse.sanction protection 0 ⟨d,0⟩ true))
theorem shield :
    capital .quotation (file 0) assessment 3=some 0 ∧
    capital .quotation (file 0) assessment 4=some 10000 ∧
    price (capital .quotation (file 0) assessment) historical 3 2 365 (fun _ => 365)=some 100 ∧
    capital .quotation (file 0) (fun _ => .unknown) 3=none ∧
    capital .quotation (file 10000) (fun _ => .unknown) 4=some 0 := by decide
end Dogma.Overdue.Trials
