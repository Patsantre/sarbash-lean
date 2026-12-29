import Dogma.RetryPaperReadiness


set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.RetryPaper.Readiness.Tests

def debt : Bond := ⟨7,2,5,.agreement,10,20,.doAct,.money 1,100⟩
def paid : Item Delivery := ⟨9,2,⟨4,1⟩,⟨7,10,20,.money 1,67⟩⟩
def bid : Offer :=
  ⟨⟨10,2,⟨5,1⟩,⟨7,10,20,.money 1,33⟩⟩,1,true,some ⟨7,10,10,20,⟨5,1⟩⟩⟩
def addr (k : Nat) (u : Moment) : Receipt.Address := ⟨7,k,20,10,u⟩
def sheet (k n : Nat) (u : Moment) : Receipt.Reply := ⟨addr k u,some n,false,none⟩
def reject (k : Nat) (u : Moment) : Notice := ⟨⟨addr k u,.issue⟩,none⟩
def refusal := reject 10 ⟨5,2⟩
def pair : Pair := (bid,refusal)
def p67 := sheet 9 67 ⟨7,2⟩
def p33 := sheet 10 33 ⟨8,3⟩
def record (rs : List Receipt.Reply) : File :=
  ⟨debt,paid,⟨true,false,true,[],.citation,.ordinary⟩,[⟨.term,1⟩],⟨5,2⟩,⟨12,1⟩,
   ⟨.last,.always⟩,none,true,true,none,[bid],[refusal],rs⟩
def bad67 := sheet 9 66 ⟨6,1⟩
def bad33 := sheet 10 32 ⟨6,2⟩
def early := [bad67,bad33]
def late := [sheet 9 68 ⟨9,2⟩,sheet 10 34 ⟨9,3⟩]
def allDocs := early ++ [p67,p33] ++ late
def second := reject 10 ⟨8,4⟩
def renewed (rs : List Receipt.Reply) := {record rs with notices:=[refusal,second]}
def issued := renewed allDocs
def promise := renewed (early ++ [p67] ++ late)
def assent (n := 33) (u : Moment := ⟨8,3⟩) : OfferToSign := ⟨addr 10 u,n,true⟩
def run (f : File) (xs : Log) (pos : Nat) (i := 67) := inspect ⟨f,[]⟩ xs ⟨8,pos⟩ i
def state (n : Nat) (k d : Bool) : Option Result := some ⟨⟨67,33,0⟩,n,false,[],[],k,d⟩

theorem renewedRefusal :
    run issued [] 2 = state 0 true false ∧
    run issued [] 3 = state 0 false true ∧
    run issued [] 4 = state 0 false true ∧
    run promise [assent 33] 2 = state 0 true false ∧
    run promise [assent 33] 3 = state 0 false true ∧
    run promise [assent 33] 4 = state 0 true false ∧
    run promise [assent 33] 4 66 = state 0 false false ∧
    run promise [assent 33] 4 99 = state 0 true false ∧
    run promise [assent 33] 4 100 = state 0 false false := by
  repeat' first | apply And.intro | rfl

theorem limited :
    run promise [assent 32] 3 = state 0 true false ∧
    run promise [{assent 33 with available:=false}] 3 = state 0 true false ∧
    run promise [{assent 33 with address:=addr 9 ⟨8,3⟩}] 3 = state 0 true false ∧
    run promise [assent 33,assent 33 ⟨8,5⟩] 4 = state 0 true false ∧
    run promise [assent 33,assent 33 ⟨8,5⟩] 5 = state 0 false true ∧
    run promise [assent 33,assent 33 ⟨8,4⟩] 3 = state 0 false true ∧
    run promise [assent 33,assent 33 ⟨8,4⟩] 4 = none ∧
    run {promise with lost:=some ⟨8,4⟩} [assent 33] 4 = state 0 false true ∧
    run (renewed []) [assent 33] 4 = state 67 true false ∧
    run (renewed []) [⟨addr 9 ⟨8,3⟩,67,true⟩] 4 = state 67 true false := by
  repeat' first | apply And.intro | rfl

end Dogma.RetryPaper.Readiness.Tests
