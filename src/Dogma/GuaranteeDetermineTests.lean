import Dogma.GuaranteeDetermine
import Dogma.GuaranteeSettleTests
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 18000
namespace Dogma.Guarantee.Settlement.Samples.Tests
open Trial Call

def varied : Price := .add fixed (.subtract (.atMost 2 (.observed 7)) (.atMost 1 (.observed 7)))
def separated : Price := .add fixed (.subtract (.atMost 1 (.observed 7)) (.atMost 2 (.observed 8)))
def later : Price := .fromDay 14 capped varied
def provided (n : Nat) : Feed := fun k d => if k=7 ∧ d=14 then some n else none
def inspect (q : Price) (f := silent) (x := amended) (e := Recourse.order) :=
  pay (main q) x e Recourse.time f (fun _ => false) [7] 2

theorem prices :
    answer silent 14 [7] 2 capped=.unique 100 ∧
    answer silent 14 [7] 2 varied=.different ∧
    answer silent 14 [7] 1 capped=.outside ∧
    answer silent 14 [7] 2 separated=.outside ∧
    answer silent 14 [7,8] 2 separated=.different ∧
    answer silent 14 [7,7] 2 capped=.unique 100 ∧
    answer silent 13 [7] 2 later=.unique 100 ∧
    answer silent 14 [7] 2 later=.different ∧
    answer (provided 700) 14 [] 0 later=.unique 101 ∧
    answer (provided 700) 14 [] 0 (.observed 7)=.unique 700 ∧
    answer silent 14 [7] 2 (.observed 7)=.outside := by
  repeat' first | apply And.intro | rfl

theorem singlePayment :
    test capped=.error .noCalculation ∧ inspect capped=.ok (0,0,100) ∧
    inspect varied=.error .noCalculation ∧
    inspect varied (provided 700)=.ok (1,0,100) ∧
    inspect varied (provided 700) amended partialPay=.ok (61,60,40) ∧
    inspect capped silent {amended with requested:=101}=.error .rejected ∧
    inspect capped silent {amended with main:={amended.main with fromParty:=4}}=.error .rejected ∧
    inspect capped silent amended {Recourse.order with what:={Recourse.order.what with received:=false}}=
      .error .notRecorded := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Settlement.Samples.Tests

namespace Dogma.Guarantee.Settlement.Samples
open Trial Call Ledger

def account (p : File) (f : Request) (e : Item Payment) (t : Moment) (data : Feed)
    (a : Aspect → Bool) (ks : List Key) (m : Nat) :=
  ((report p f e t data a).1,answer data e.time.day ks m p.original.quantity,
    pay p f e t data a ks m)

theorem retained (p f e t data a ks m) :
    (account p f e t data a ks m).1=some e ↔ transfer p f e t=true :=
  receipt p f e t data a

theorem old (p f e t data a ks m z)
    (h : run p f e t data a=.ok z) (range : covered data e.time.day ks m p.original.quantity=true) :
    pay p f e t data a ks m=.ok z := by
  obtain ⟨b,c,d,g,i,n,u,w⟩ := (run_iff ..).mp h
  exact (payment ..).mpr ⟨range,b,c,d,g,i,n,sound u,w⟩

open Tests in
theorem preserveCash :
    let read := fun q => account (main q) amended Recourse.order Recourse.time silent (fun _ => false) [7] 2
    read varied=(some Recourse.order,.different,.error .noCalculation) ∧
    read left=(some Recourse.order,.outside,.error .noCalculation) ∧
    read capped=(some Recourse.order,.unique 100,.ok (0,0,100)) := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Settlement.Samples
