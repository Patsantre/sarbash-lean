import Dogma.FineReduction
import Dogma.ForfeitConsensusTests
set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 13000000
namespace Dogma.Forfeit.Court.Bench.Tests
open Law.File.Fine.Tests (x unknown byLaw charge)
open Redress.Fault.Trials (day yes no)
def suit : Claim := ⟨x,33,90,day 5,x.calendar.debt,day 4,5,.contract⟩
def act : Claim := {suit with page:=byLaw,original:=7,origin:=.statute}
def petition : Motion := ⟨33,90,2,true,⟨5,1⟩⟩
def strong : Redress.Fault.Finding := ⟨day 6,.yes⟩
def proof : Proofs := ⟨⟨33,90,2,3⟩,day 7,[petition],strong,strong,strong,false⟩
def onlyObvious := {proof with danger:=no,extraordinary:=no}
def noneFiled := {proof with requests:=[]}
def tryCase (c : Claim) (e : Proofs) (n := 3) := common text .preserve c e n
def motion (m : Motion) := tryCase suit {proof with requests:=[m]}
def family :=
  let f := x.incident.file
  let a := {f with facts:={f.facts with businessPerson:=false,inBusiness:=false},review:=⟨no,no⟩}
  {suit with page:={x with incident:={x.incident with file:=a}}}

theorem request :
    tryCase suit proof=true ∧ tryCase suit proof 5=true ∧ tryCase suit proof 6=false ∧
    tryCase suit noneFiled=false ∧ tryCase suit noneFiled 5=true ∧
    motion {petition with sender:=3}=false ∧ motion {petition with docket:=34}=false ∧
    motion {petition with penalty:=91}=false ∧ motion {petition with filed:=day 3}=false ∧
    motion {petition with filed:=day 5}=true ∧ motion {petition with filed:=⟨7,1⟩}=false ∧
    tryCase suit {proof with obvious:=yes}=false ∧
    tryCase suit {proof with obvious:=⟨⟨7,1⟩,.yes⟩}=false ∧
    tryCase family noneFiled=true ∧ tryCase family {noneFiled with obvious:=no}=false := by
  repeat' first | apply And.intro | rfl

theorem source :
    tryCase suit onlyObvious=false ∧ tryCase act onlyObvious=true ∧
    tryCase {suit with origin:=.statute} onlyObvious=false ∧
    tryCase {suit with original:=4} proof=false ∧
    tryCase {suit with missed:=⟨4,1⟩} proof=false ∧
    tryCase {suit with principal:={suit.principal with deal:=5}} proof=false ∧
    tryCase {suit with page:=unknown} proof=false ∧
    tryCase {suit with page:=charge 3} proof=false ∧
    tryCase {act with page:=charge 7} onlyObvious=true ∧
    tryCase {act with page:={charge 7 with view:=.citation}} onlyObvious=false ∧
    tryCase suit {proof with about:={proof.about with creditor:=4}} 5=false ∧
    tryCase suit {proof with danger:=⟨day 6,.no⟩,alreadyReceived:=true}=false ∧
    (3-5:Nat)=3-3 ∧ (4-5:Nat)<4-3 := by
  repeat' first | apply And.intro | rfl | decide
end Dogma.Forfeit.Court.Bench.Tests
