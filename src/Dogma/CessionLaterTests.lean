import Dogma.CessionLaterPayment
import Dogma.CessionMailTrials
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Dogma.Cession.Priority.Later

theorem order (v x y p box t ns c) :
    review v x y p box t ns c=review v y x p box t ns c := by
  unfold review
  rw [Power.symmetric x y t]

namespace Tests
open Power.Tests (x y)
open Mail.Trials (letter inbox)
def cash : Payment := ⟨⟨81,17,⟨8,2⟩,⟨7,2,7,.money 1,60⟩⟩,y.m,false⟩
def mine : Notice := ⟨7,11,x.m,3,.actual,⟨5,1⟩,⟨9,1⟩⟩
def other (i : Nat) : Notice := ⟨7,11,x.m,7,.should,⟨8,i⟩,⟨9,2⟩⟩
def book : Reading := ⟨.author,.described,.payment,.documented⟩
def quote : Reading := ⟨.alternative,.quoted,.payment,.documented⟩
def lookup (v : Reading) (ls : List Mail.Letter) (ns : List Notice := [mine,other 1])
    (c := true) (t : Moment := ⟨9,2⟩) :=
  (review v x y cash (inbox ls) t ns c).map fun z =>
    (z.notice,z.former,z.later,z.options)
def atPos (i : Nat) := letter x.m 3 8 i

theorem two :
    review book y x cash (inbox []) ⟨9,2⟩ [mine,other 1] true=
      some ⟨6,3,7,60,.uninformed,.yes,.yes,[(true,true)]⟩ ∧
    lookup quote []=some (.uninformed,.yes,.yes,[(true,false),(false,true)]) ∧
    lookup book [] [mine,other 3]=some (.uninformed,.yes,.no,[(true,false)]) ∧
    lookup {book with instant:=.second} []=lookup book [] [mine,other 3] ∧
    lookup book [] [mine,other 1] false ⟨9,1⟩=
      some (.uninformed,.yes,.unknown,[(true,false),(true,true)]) ∧
    lookup book [] [{mine with about:=y.m}]=
      some (.uninformed,.no,.no,[(false,false)]) ∧
    lookup {book with awareness:=.personal} [] []=lookup book [] [mine] := by
  repeat' first | apply And.intro | rfl

theorem delivery :
    lookup book [atPos 1]=some (.informed,.yes,.yes,[]) ∧
    lookup book [atPos 2]=some (.tie,.yes,.yes,[]) ∧
    lookup book [atPos 3]=lookup book [] ∧
    lookup book [atPos 2,atPos 1]=lookup book [atPos 1] ∧
    lookup quote [atPos 1]=some (.informed,.yes,.yes,[(true,false),(false,true)]) ∧
    lookup book [letter y.m 3 8 1]=lookup book [] := by
  repeat' first | apply And.intro | rfl

def take (p : Payment) := (review book x y p (inbox []) ⟨9,2⟩ [mine] true).isSome
def receipt (d : Delivery) := {cash with receipt:={cash.receipt with what:=d}}
theorem controls :
    take cash=true ∧ take (receipt ⟨7,2,7,.money 1,1⟩)=true ∧
    take (receipt ⟨7,2,7,.money 1,0⟩)=false ∧ take (receipt ⟨7,2,7,.money 1,101⟩)=false ∧
    take (receipt ⟨7,2,7,.money 2,60⟩)=false ∧ take (receipt ⟨8,2,7,.money 1,60⟩)=false ∧
    take (receipt ⟨7,2,6,.money 1,60⟩)=false ∧ take (receipt ⟨7,3,7,.money 1,60⟩)=false ∧
    take {cash with agent:=true}=false ∧ take {cash with relied:=x.m}=false ∧
    take {cash with receipt:={cash.receipt with uid:=11}}=false ∧
    take {cash with receipt:={cash.receipt with deal:=18}}=false ∧
    take {cash with receipt:={cash.receipt with time:=⟨5,2⟩}}=false ∧
    take {cash with receipt:={cash.receipt with time:=⟨9,3⟩}}=false ∧
    take {cash with receipt:=Power.Tests.paid y 60}=false := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Cession.Priority.Later
