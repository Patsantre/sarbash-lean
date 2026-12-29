import Dogma.PromiseBook
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
namespace Dogma.Personal.Promise.Portfolio.Tests
open Window (owed)
open Obligations.Surety (Receipt)
def late : File := ⟨loan 9 50,⟨3,3⟩,some ⟨3,5⟩⟩
def loans := [owed old,owed fresh,owed late]
def receipt (i := 100) (k := 20) (t := Moment.mk 2 1) : Item (Receipt Key) :=
  ⟨81,11,t,⟨6,t.day,.principal,k,some i⟩⟩
def data : Credit := ⟨bank,1,true,true,⟨1,1⟩,⟨3,7⟩,.yes,[receipt]⟩
def maxFor (c : Credit) (xs := loans) := value c 100 xs
def splitFor (ns : List Nat) (c := data) := submit c 100 loans ns
theorem ceiling :
    maxFor data=some 80 ∧ maxFor data loans.reverse=some 80 ∧
    splitFor [70,10,0]=true ∧ splitFor [0,30,50]=true ∧
    splitFor [70,20,0]=false ∧ splitFor [0,0,80]=false ∧
    splitFor [0,0,50]=false ∧ splitFor [70,10]=false ∧
    maxFor data (owed old::loans)=none ∧ maxFor data []=some 0 ∧
    maxFor {data with later:=false}=some 70 ∧
    splitFor [0,30,50] {data with later:=false}=false ∧
    splitFor [70,10,0] {data with before:=false}=false ∧
    splitFor [0,30,50] {data with before:=false}=true ∧
    maxFor {data with later:=false,before:=false}=none ∧
    maxFor {data with deed:={bank with business:=false}}=none ∧
    maxFor {data with deed:={bank with totalPaymentLimit:=none}}=none ∧
    maxFor {data with currency:=2}=none ∧ maxFor {data with complete:=.unknown}=none := by
  repeat' first | apply And.intro | rfl

def limit (xs : List (Item (Receipt Key))) := maxFor {data with journal:=xs}
theorem ledger :
    limit []=some 100 ∧ limit [receipt 101]=some 100 ∧
    limit [receipt 100 20 ⟨3,8⟩]=some 100 ∧ limit [receipt 100 20 ⟨3,7⟩]=some 80 ∧
    limit [receipt 100 20 ⟨1,0⟩]=none ∧ limit [receipt,receipt]=none ∧
    limit [receipt 100 101]=none ∧ limit [receipt 100 100]=some 0 ∧
    limit [receipt,{receipt 100 20 ⟨3,1⟩ with uid:=82}]=some 60 ∧
    maxFor data [owed old,owed fresh]=some 80 ∧
    (70,10) ∈ allocate (setup data) (owed old) (owed fresh) data.cut ∧
    (0,80) ∈ allocate (setup data) (owed old) (owed fresh) data.cut ∧
    (70,11) ∉ allocate (setup data) (owed old) (owed fresh) data.cut := by
  repeat' first | apply And.intro | rfl | decide
end Dogma.Personal.Promise.Portfolio.Tests
