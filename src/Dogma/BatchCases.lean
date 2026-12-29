import Dogma.Lawsuit
set_option autoImplicit false
namespace Dogma.Exchange.Batch.Trials

def sale (n rate : Nat) (s := Sequence.calendar) : Order :=
  ⟨⟨goods n,true,false,false,[⟨.terms,7,none,none⟩]⟩,price (n*rate),true,rate,s,⟨1,9⟩,{},[],false,[]⟩
def record (taken paid : Nat) : Entries :=
  (if taken = 0 then [] else [sent (goods taken) taken 1 ⟨1,1⟩]) ++
  (if paid = 0 then [] else [sent (price paid) paid 2 ⟨1,2⟩])
def seenAt (d : Nat) : Moment := ⟨d,9⟩
def cut := seenAt 2
def pack := sale 100 1
def allAtOnce := {pack with sequence:=.afterAll}
def optOut := {pack with rules:={suspend:={agreed:=some 100}}}
def result (o : Order) (r := Remedy.suspend) (v := Reading.author) (paid := 0) :=
  view v r o (record 40 paid) cut

theorem forty :
    result pack = some (.fixed 60) ∧ result pack .abandon = some (.fixed 60) ∧
    result pack .suspend .narrow = some .unstated ∧
    result {pack with rules:={suspend:={mandatory:=some 0}}} .suspend .narrow=some (.fixed 0) ∧
    result {pack with rules:={suspend:={mandatory:=some 1}}} .suspend .narrow=some .unstated ∧
    result pack .suspend .narrow 100=some (.fixed 0) ∧
    result pack .suspend .plusFull = some (.fixed 100) ∧
    result pack .abandon .narrow = some (.fixed 60) ∧
    result allAtOnce = some (.deferred 100) ∧
    result optOut = some (.fixed 100) ∧ result optOut .abandon = some (.fixed 60) ∧
    result {optOut with rules:={suspend:=⟨some 35,some 100⟩}} = some (.fixed 35) ∧
    result pack .suspend .author 50 = some (.fixed 50) ∧
    exercise .suspend 100 60 = ⟨40,60,0⟩ ∧ exercise .abandon 100 60 = ⟨40,0,60⟩ := by decide

def noRule := {pack with supply:={pack.supply with provisions:=[]}}
def piece := sent (goods 100) 40 1 ⟨1,1⟩

theorem reached :
    result noRule = none ∧ result {noRule with voluntaryPieces:=[1]} = some (.fixed 60) ∧
    result {pack with divisiblePrice:=false} = some .outside ∧
    result {pack with supply:={pack.supply with separable:=false}} = none ∧
    result {pack with unitPrice:=0} = none ∧
    totals pack [piece,{piece with time:=⟨1,2⟩}] cut = none ∧
    totals pack [{piece with deal:=8}] cut = none ∧
    totals pack [{piece with what:={piece.what with recipient:=2}}] cut = none ∧
    totals pack [piece] ⟨1,0⟩ = some ⟨0,0⟩ ∧ totals pack [piece] ⟨1,1⟩ = some ⟨40,0⟩ ∧
    totals pack (record 101 0) cut = none ∧ totals pack (record 40 101) cut = none := by decide

def whole := sent (goods 100) 100 4 ⟨2,1⟩
def wholePayment := sent (price 100) 100 3 ⟨2,1⟩
def pre := sale 100 1 .advance
def asking (xs : Entries) (v : Barrier) (e : EvidenceAtTrial) (r : Rule := {}) :=
  sue v pre r xs cut e (priceClaim pre 100) none

theorem advancePrice :
    asking [whole] .accepted {} = some .pass ∧
    asking [] .accepted {pending:=some whole} = some .insufficient ∧
    asking [] .handed {pending:=some whole} = some .insufficient ∧
    asking [] .handed {pending:=some whole,physicallyTransferred:=true} = some .pass ∧
    asking [] .tender {pending:=some whole} = some .pass ∧
    asking [] .accepted {pending:=some whole,physicallyTransferred:=true} = some .insufficient ∧
    asking [] .tender {pending:=some {whole with deal:=8}} = some .insufficient ∧
    asking [] .accepted {} {agreed:=some true} = some .pass ∧
    asking [] .accepted {} ⟨some false,some true,false⟩ = some .insufficient ∧
    sue .accepted pre {} [whole] cut {} {priceClaim pre 100 with fromPerson:=1} none = some .wrongParty := by decide

def together : EvidenceAtTrial := {reciprocalJudgment:=true,synchronized:=true}
theorem either_side :
    sue .accepted pack {} [] cut together (priceClaim pack 100) none = some .insufficient ∧
    sue .synchronous pack {} [] cut together (priceClaim pack 100) none = some .insufficient ∧
    sue .extendedSync pack {} [] cut together (priceClaim pack 100) none = some .pass ∧
    sue .synchronous pack {} [] cut together (goodsClaim pack 100) none = some .pass ∧
    sue .synchronous pre {} [] cut together (priceClaim pre 100) none = some .pass ∧
    sue .synchronous pack {} [piece] cut together (priceClaim pack 41) none = some .insufficient ∧
    sue .synchronous pack {} [piece] cut together (priceClaim pack 40) none = some .pass ∧
    sue .synchronous pack {} [] cut {together with synchronized:=false} (goodsClaim pack 100) none =
      some .insufficient ∧
    sue .synchronous pack {} [] cut {together with synchronized:=false} (priceClaim pack 100) none =
      some .insufficient ∧
    sue .accepted pack {} [] cut {} (goodsClaim pack 100) none = some .insufficient ∧
    sue .accepted pack {} [wholePayment] cut {} (goodsClaim pack 100) none = some .pass ∧
    sue .accepted pack {} [whole] cut {} (priceClaim pack 100) none = some .pass ∧
    sue .accepted pre {} [] cut {} (goodsClaim pre 100) none = some .early ∧
    sue .accepted allAtOnce {} [piece] cut {} (priceClaim allAtOnce 40) none = some .early ∧
    sue .accepted pack {} [piece] cut {} (priceClaim pack 40) none = some .pass ∧
    sue .accepted pack {} [piece] cut {} (priceClaim pack 41) none = some .insufficient := by decide

def hold (n : Nat) : Hold := ⟨⟨8,7,⟨2,0⟩,⟨1,0,8⟩⟩,n⟩
def fixed := [piece,sent (goods 100) 60 3 ⟨3,1⟩]
theorem cured :
    reserved pack fixed ⟨3,0⟩ .seller (some (hold 60)) = some 60 ∧
    reserved pack fixed ⟨3,1⟩ .seller (some (hold 60)) = some 0 ∧
    reserved pack fixed ⟨3,1⟩ .seller (some (hold 61)) = none ∧
    reserved pack fixed ⟨3,1⟩ .seller (some {hold 60 with delivery:={ (hold 60).delivery with uid:=1 }}) = none ∧
    sue .accepted pack {} fixed ⟨3,0⟩ {} (priceClaim pack 100) (some (hold 60)) = some .suspension ∧
    sue .accepted pack {} fixed ⟨3,1⟩ {} (priceClaim pack 100) (some (hold 60)) = some .pass ∧
    view .author .abandon pack fixed ⟨3,1⟩ = some (.fixed 0) ∧
    view .author .suspend optOut fixed ⟨3,1⟩ = some (.fixed 0) := by decide

theorem grace_period :
    dueByCall pack DemandTime.blank (seenAt 10) [call] [whole] 100 = [some .early] ∧
    dueByCall pack DemandTime.blank (seenAt 11) [call] [whole] 100 = [some .pass] ∧
    dueByCall pack DemandTime.blank (seenAt 11) [call] [] 100 = [some .insufficient] ∧
    dueByCall pack DemandTime.blank (seenAt 11) [] [whole] 100 = [] := by decide

theorem differentActions :
    dueByCall pack DemandTime.blank (seenAt 11) [{call with uid:=whole.uid}] [whole] 100 = [] ∧
    dueByCall pack DemandTime.blank (seenAt 11) [call,call] [whole] 100 = [] ∧
    sue .tender pack {} [] cut {pending:=some {whole with uid:=8}}
      (priceClaim pack 40) (some (hold 60)) = none ∧
    sue .tender pack {} [] cut {pending:=some whole}
      (priceClaim pack 40) (some (hold 60)) = some .pass := by decide

def paired (x : Item Delivery) :=
  sue .synchronous pack {} [] cut {together with pending:=some x} (goodsClaim pack 100) none

theorem rightDay :
    paired {wholePayment with time:=⟨3,1⟩}=some .pass ∧
    paired {wholePayment with time:=⟨2,9⟩}=some .insufficient ∧
    paired {wholePayment with deal:=18}=some .pass ∧
    paired {wholePayment with what:={wholePayment.what with recipient:=99}}=some .pass ∧
    paired whole=some .insufficient ∧ paired wholePayment=some .insufficient ∧
    sue .synchronous pack {} [{wholePayment with time:=⟨3,1⟩}] cut together
      (goodsClaim pack 100) none=some .pass := by decide

section Closing
def acceptedOnce := {noRule with voluntaryPieces:=[1]}
def onceByTerms :=
  {noRule with supply:={noRule.supply with provisions:=[⟨.terms,7,some 1,some 40⟩]}}
def dailyForty := {onceByTerms with daily:=[(1,40)]}
def otherForty := {piece with uid:=5,time:=⟨1,2⟩}
def demandLot (o : Order) (xs : Entries) (n : Nat) :=
  sue .accepted o {} xs cut {} (goodsClaim o n) none
def waitCash := {pre with awaitWhole:=true}
def afterCash := record 0 40 ++ [sent (goods 100) 10 5 ⟨1,3⟩]

theorem buyerPart :
    demandLot pre (record 0 40) 40 = some .pass ∧
    demandLot pre (record 0 40) 41 = some .insufficient ∧
    demandLot pre afterCash 30 = some .pass ∧ demandLot pre afterCash 31 = some .insufficient ∧
    demandLot waitCash (record 0 40) 40 = some .early ∧
    demandLot waitCash (record 0 100) 40 = some .pass ∧
    demandLot (sale 100 2 .advance) (record 0 41) 20 = some .pass ∧
    demandLot (sale 100 2 .advance) (record 0 41) 21 = some .insufficient := by decide

def stand (qty : Nat) : Hold := ⟨⟨13,7,⟨2,0⟩,⟨0,1,7⟩⟩,qty⟩
def haltAt (o : Order) (xs : Entries) (n : Nat) :=
  sue .accepted o {} xs cut {} (goodsClaim o n) (some (stand 60))
def laterCash := record 0 40 ++ [sent (price 100) 60 6 ⟨2,2⟩]

theorem opposite :
    haltAt pre (record 0 40) 40 = some .pass ∧
    haltAt pre (record 0 40) 41 = some .suspension ∧
    haltAt pre afterCash 30 = some .pass ∧
    haltAt pre afterCash 31 = some .suspension ∧
    reserved pre laterCash cut .buyer (some (stand 60)) = some 0 ∧
    reserved pre laterCash ⟨2,1⟩ .buyer (some (stand 60)) = some 60 ∧
    reserved pre laterCash ⟨2,1⟩ .buyer (some (stand 61)) = none ∧
    reserved pre laterCash ⟨2,1⟩ .buyer (some (hold 60)) = none ∧
    sideLimit (sale 100 2 .advance) (record 0 41) cut .buyer = none ∧
    sideLimit (sale 100 2 .advance) (record 0 40) cut .buyer = some 80 := by decide

theorem perDay :
    totals onceByTerms [piece,otherForty] cut=some ⟨80,0⟩ ∧
    totals dailyForty [piece,otherForty] ⟨1,1⟩=some ⟨40,0⟩ ∧
    totals dailyForty [piece,otherForty] cut=none ∧
    sue .accepted dailyForty {} [piece,otherForty] cut {} (priceClaim pack 80) none=none ∧
    sue .tender dailyForty {} [piece] cut {pending:=some otherForty} (priceClaim pack 80) none=
      some .insufficient ∧
    sue .tender onceByTerms {} [piece] cut {pending:=some otherForty} (priceClaim pack 80) none=
      some .pass := by decide

def remainder (n : Nat) := sent (goods 100) n 3 ⟨3,1⟩
def askAll (o : Order) (t : Moment) :=
  sue .accepted o {} fixed t {} (priceClaim o 100) (some (hold 60))

theorem lastPart :
    totals acceptedOnce fixed ⟨3,1⟩=some ⟨100,0⟩ ∧
    totals onceByTerms fixed ⟨3,1⟩=some ⟨100,0⟩ ∧
    reserved acceptedOnce fixed ⟨3,1⟩ .seller (some (hold 60))=some 0 ∧
    askAll acceptedOnce ⟨3,0⟩=some .suspension ∧ askAll acceptedOnce ⟨3,1⟩=some .pass ∧
    askAll onceByTerms ⟨3,1⟩=some .pass ∧
    totals onceByTerms [piece,remainder 59] ⟨3,1⟩=none ∧
    totals acceptedOnce [piece,remainder 61] ⟨3,1⟩=none ∧
    totals acceptedOnce (record 40 15 ++ [remainder 60]) ⟨3,1⟩=some ⟨100,15⟩ ∧
    totals acceptedOnce [remainder 60] ⟨3,1⟩=none ∧
    totals acceptedOnce [piece,{remainder 60 with uid:=1}] ⟨3,1⟩=none ∧
    totals noRule fixed ⟨3,1⟩=none := by decide

def offered (v : Barrier) (o : Order) (xs : Entries) (p : Item Delivery) (n : Nat) :=
  sue v o {} xs ⟨3,1⟩ {pending:=some p,physicallyTransferred:=true} (priceClaim o n) none
def rigid := {pack with supply:={pack.supply with separable:=false}}
def onePrice := {pack with divisiblePrice:=false}

theorem withoutReceipt :
    offered .tender acceptedOnce [] piece 40 = some .insufficient ∧
    offered .handed acceptedOnce [] piece 40 = some .insufficient ∧
    offered .tender onceByTerms [] piece 40 = some .pass ∧
    offered .handed onceByTerms [] piece 40 = some .pass ∧
    offered .accepted onceByTerms [] piece 40 = some .insufficient ∧
    offered .tender acceptedOnce [piece] (remainder 60) 100 = some .pass ∧
    offered .tender acceptedOnce [piece] (remainder 59) 99 = some .insufficient ∧
    offered .tender acceptedOnce [piece] {remainder 60 with time:=⟨1,0⟩} 100 = some .insufficient ∧
    offered .tender rigid [] piece 40 = none ∧ offered .handed rigid [] piece 40 = none ∧
    offered .tender onePrice [] piece 40 = none ∧
    sue .accepted onePrice {} [piece] cut {} (priceClaim onePrice 40) none=none ∧
    sue .accepted onePrice {} [whole] cut {} (priceClaim onePrice 100) none=some .pass := by decide

theorem singleCall :
    dueByCall pack DemandTime.blank (seenAt 11) [call,{call with uid:=12,time:=⟨1,2⟩}]
      [whole] 100 = [some .pass] := by decide
end Closing
end Dogma.Exchange.Batch.Trials

namespace Dogma.Exchange.Trials
theorem freshLoss :
    general ordinary loss=10 ∧ general ordinary {loss with id:=7}=0 ∧
    general ordinary {loss with id:=8}=0 ∧
    once .both ordinary (chosen .abandon) cutoff false {loss with id:=7}=0 := by decide
end Dogma.Exchange.Trials
