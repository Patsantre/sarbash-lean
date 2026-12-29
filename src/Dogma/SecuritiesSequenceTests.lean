import Dogma.SecuritiesSequenceJoint
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.SecuritiesPerformance.Sequence
open Cession (Right)
open SecurityInKind
namespace Trial
open Cession
set_option maxRecDepth 8000
set_option maxHeartbeats 6200000



def debt (o : Object) (n : Nat) (k : Person := 2) : Right :=
  ⟨⟨51,52,53,.agreement,1,k,.doAct,o,n⟩,.ordinary,⟨⟨4,1⟩,some 55,some 56⟩⟩
def paper (g : Person) : Personal.Instrument :=
  {id:=54,debtor:=1,creditor:=2,surety:=g,formation:=.writtenAgreement,
   effectiveFrom:=3,scope:=.specified 51,totalPaymentLimit:=none}
def issue : Object := .right 70
def cash : Object := .money 8
def stop : Moment := ⟨8,3⟩
def file (p : Bool) (cap : Nat) (g : Person := 3) : Case :=
  let b := (debt issue 13).b
  let doc := if p then Deed.lien ⟨54,51,g⟩ .yes ⟨3,0⟩ ⟨8,2⟩ else .surety (paper g) .inKind
  ⟨if p then .direct else .material, ⟨doc,b,issue,cap,{divisible:=true}⟩,
   debt issue 13,⟨1,0⟩,some ⟨4,2⟩,
   ⟨54,52,⟨3,0⟩,⟨b,g,if p then .pledger else .surety,.contract .yes,cap,⟨.yes,.yes⟩,[],.yes⟩⟩,
   ⟨70,.yes,⟨71,g⟩,⟨72,2⟩,⟨5,1⟩,cap,.yes,.yes⟩,[]⟩



def lot (p : Bool) (n day id : Nat) (g : Person := 3) : Lot :=
  ⟨⟨⟨54,52,51,1,2,g,⟨day,2⟩⟩,⟨54,⟨id,52,⟨day,1⟩,⟨51,g,2,issue,n⟩⟩,n⟩,⟨day,0⟩,
      .accepted ⟨id+1,52,⟨day,2⟩,⟨2,51,id,.yes⟩⟩ n,
      ⟨id,54,1,if p then .pledger else .surety,if p then .yes else .unknown⟩,
      .yes,.yes,some ⟨day,3⟩⟩,
    ⟨id+2,52,⟨day,1⟩,⟨id,70,.pay 51,⟨71,g⟩,⟨72,2⟩,n,.yes,.yes⟩⟩⟩
def a (p : Bool) := lot p 4 6 101
def b (p : Bool) := lot p 2 8 111

def own (id day pos n : Nat) : Item Delivery := ⟨id,52,⟨day,pos⟩,⟨51,1,2,issue,n⟩⟩
def steps (p : Bool) := [a p,b p]
def lineOf (p : Bool) (xs : List (Item Delivery)) (cap := 6) :=
  Request.securities {file p cap with prior:=xs} (steps p)
def query (p : Bool) (xs : List (Item Delivery)) (cap := 6) : Input :=
  ⟨stop,[lineOf p xs cap],[]⟩
def report (h : Input) := (result h).map fun ys =>
  ys.map fun v => (v.awards.map (fun z =>
    (z.share.prior.b.units,z.share.acquired.b.units,z.share.acquired.b.creditor,z.free)),
    v.balance.b.units,v.room)
def atDay (p : Bool) (d : Nat) (n := 1) (pos := 2) :=
  report (query p [own 90 d pos n])
def middle := [([(9,4,3,2),(6,2,3,0)],6,0)]

theorem threePositions (p : Bool) :
    evaluate (query p [own 90 7 2 1])=none ∧
    result (query p [own 90 5 2 1])=evaluate (query p [own 90 5 2 1]) ∧
    atDay p 5=some [([(8,4,3,2),(6,2,3,0)],6,0)] ∧
    atDay p 7=some middle ∧
    atDay p 8 1 3=some [([(9,4,3,2),(7,2,3,0)],6,0)] ∧
    atDay p 7 7=some [([(9,4,3,2),(0,2,3,0)],0,0)] ∧
    atDay p 7 8=none ∧ atDay p 8 8 3=none := by
  cases p <;> repeat' first | apply And.intro | rfl

theorem edges (p : Bool) :
    atDay p 6 1 1=none ∧ atDay p 6 1 2=none ∧
    atDay p 6 1 3=some middle ∧ atDay p 8 1 0=some middle ∧
    atDay p 8 1 1=none ∧ atDay p 8 1 2=none ∧
    atDay p 8 1 4=none ∧
    report (query p [own 90 5 2 2,own 91 7 2 1,own 92 8 3 4])=
      some [([(7,4,3,2),(4,2,3,0)],0,0)] := by
  cases p <;> repeat' first | apply And.intro | rfl

theorem bad (p : Bool) :
    report (query p [own 101 7 2 1])=none ∧
    report (query p [own 102 7 2 1])=none ∧
    report (query p [own 113 7 2 1])=none ∧
    report {query p [own 90 7 2 1] with reserved:=[90]}=none ∧
    report (query p [own 90 7 2 1,own 90 8 3 1])=none ∧
    report (query p [own 90 7 2 1,own 91 7 1 1])=none ∧
    report (query p [own 90 7 2 1] 5)=none ∧
    report (query p [{own 90 7 2 1 with what:=⟨51,1,3,issue,1⟩}])=none ∧
    report ⟨stop,[lineOf p [own 90 7 2 1],lineOf p [own 91 7 2 1]],[]⟩=none := by
  cases p <;> repeat' first | apply And.intro | rfl

end Trial
end Dogma.SecuritiesPerformance.Sequence
