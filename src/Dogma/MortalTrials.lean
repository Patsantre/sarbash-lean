import Dogma.MortalClaims
set_option autoImplicit false
namespace Dogma.Mortal.Tests
open Cession (Side)
def day (d : Nat) : Moment := ⟨d,0⟩
def neutral : Link := ⟨false,false⟩
def named : Link := ⟨true,false⟩
def special : Link := ⟨false,true⟩
def common : Profile := ⟨neutral,neutral⟩
def loan (n : Nat) := (Cession.Trials.claim n).b
def event (p : Person) : Death := ⟨55,p,day 4⟩
def borrower (s : Side) (n : Nat) : Case :=
  ⟨loan n,common,s,event (party (loan n) s),[]⟩
def assent (p k : Person) : Assent := ⟨55,p,k,day 5,day 6,true,40,0⟩
def now := day 8
def transfer (f : Case) (a : Assent) (excepted := false) :=
  (enforce f a now now true excepted false).map fun r =>
   (r.1.debtor,r.1.creditor,r.1.units,r.2.1,r.2.2)
def small (k n : Nat) (t : Moment) (d c : Nat) : Item Delivery :=
  ⟨k,17,t,⟨7,d,c,.money 1,n⟩⟩
def first := small 1 3 (day 3) 2 3
def debt := {borrower .debtor 10 with receipts:=[first]}
def right := {borrower .creditor 10 with receipts:=[first]}
def subsequent (f : Case) (a : Assent) (q : Item Delivery) :=
  balanceOf f a now now true false false [q]

theorem loan3810 :
    transfer (borrower .debtor 50) (assent 2 3)=some (3,3,50,.gone,0) ∧
    transfer (borrower .debtor 50) (assent 2 3) true=some (3,3,50,.retained,0) ∧
    transfer (borrower .debtor 50) (assent 2 6)=some (6,3,50,.separate,40) ∧
    transfer (borrower .creditor 50) (assent 3 2)=some (2,2,50,.gone,0) ∧
    transfer (borrower .creditor 50) (assent 3 6)=some (2,6,50,.separate,50) ∧
    transfer (borrower .debtor 50) {assent 2 6 with consumed:=15}=some (6,3,50,.separate,25) ∧
    surety (borrower .debtor 50) (assent 2 6) now now true false false 50 50 40=
      some (50,0,50,0,10) ∧
    surety (borrower .debtor 50) (assent 2 6) now now true false false 50 50 41=none ∧
    surety (borrower .debtor 50) (assent 2 3) now now true false false 50 50 0=none := by
  repeat' first | apply And.intro | rfl

theorem consent :
    outcome debt (day 4) true=some (.estate,7) ∧
    acquire debt (assent 2 6) (day 4) now true=none ∧
    acquire debt (assent 2 6) (day 5) (day 5) true=none ∧
    acquire debt (assent 2 6) (day 5) (day 6) true=some {loan 7 with debtor:=6} ∧
    transfer debt {assent 2 6 with accepted:=false}=none ∧
    transfer debt {assent 2 6 with estate:=7}=none ∧ transfer debt (assent 3 6)=none ∧
    transfer debt (assent 2 2)=none ∧ transfer debt {assent 2 6 with date:=day 3}=none ∧
    transfer debt (assent 2 6)=some (6,3,7,.separate,7) ∧
    transfer right (assent 3 6)=some (2,6,7,.separate,7) ∧
    subsequent right (assent 3 6) (small 2 2 (day 7) 2 6)=some (5,5,0) ∧
    subsequent right (assent 3 6) (small 2 2 (day 7) 2 3)=none ∧
    subsequent debt (assent 2 6) (small 2 2 (day 7) 6 3)=some (5,5,0) ∧
    subsequent debt (assent 2 6) (small 1 2 (day 7) 6 3)=none ∧
    subsequent debt (assent 2 6) (small 2 2 (day 4) 6 3)=none ∧
    transfer {debt with receipts:=[{first with time:=day 4}]} (assent 2 6)=none := by
  repeat' first | apply And.intro | rfl

def novel : Bond := {loan 1 with key:=8,object:=.work 19}
def author : Case := ⟨novel,⟨named,neutral⟩,.debtor,event 2,[]⟩
def manuscript (p : Link) := {author with
   debt:={novel with key:=9,object:=.thing 20},shape:=⟨p,neutral⟩}

theorem book3814 :
    outcome author now true=some (.ended,1) ∧
    transfer author (assent 2 6)=none ∧
    permits author.shape .debtor .singular=false ∧
    outcome (manuscript neutral) now true=some (.estate,1) ∧
    outcome (manuscript special) now true=some (.ended,1) ∧
    outcome {author with role:=.creditor,death:=event 3} now true=some (.estate,1) ∧
    outcome debt now true=some (.estate,7) ∧ author.debt.deal=debt.debt.deal ∧
    author.debt.key≠debt.debt.key ∧
    outcome {author with death:=event 9} now true=some (.original,1) := by
  repeat' first | apply And.intro | rfl | decide

def inherited (p : Person) :=
  let e := Cession.Event.mk ⟨55,17,7,2,3,p,day 5⟩ (.inheritance p true) (some (day 6))
  (Unity.shift (Cession.Trials.claim 7) e now true false false).map fun u =>
    (u.1.acquired.b,u.2)

theorem earlierLaw :
    inherited 6=(enforce right (assent 3 6) now now true false false).map (fun z => (z.1,z.2.1)) ∧
    inherited 2=(enforce right (assent 3 2) now now true false false).map (fun z => (z.1,z.2.1)) ∧
    inherited 6=some ({loan 7 with creditor:=6},.separate) ∧
    inherited 2=some ({loan 7 with creditor:=2},.gone) := by repeat' first | apply And.intro | rfl
end Dogma.Mortal.Tests
