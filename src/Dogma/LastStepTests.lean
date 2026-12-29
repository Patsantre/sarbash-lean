import Dogma.LastStep
set_option autoImplicit false
namespace Dogma.Priority.LastStep.Tests

def missing : Levels := ⟨.missing,.missing,.missing,.missing,.missing,.missing,.missing,.missing⟩
def b : Bond := ⟨3,7,1,.agreement,10,20,.doAct,.thing 6,5⟩
def levels : Issue → Levels
  | .time => {missing with obligation:=.resolved ⟨314,0⟩}
  | .place => {missing with contract:=.resolved ⟨8,7⟩,obligation:=.resolved ⟨316,0⟩}
  | .parts => {missing with principles:=.resolved ⟨9,2⟩}
  | _ => missing
def base : File := ⟨b,levels,.supply⟩
def forTime (q : Levels) (k := ContractRank.Kind.supply) :=
  consult ⟨b,fun i => if i=.time then q else levels i,k⟩ .time
def timing := levels .time
def one := Finding.resolved ⟨1,5⟩
def two := Finding.resolved ⟨2,6⟩
theorem levelsMatter :
    consult base .place=.reached .contract (.resolved ⟨8,7⟩) ∧
    consult base .time=.reached .obligation (.resolved ⟨314,0⟩) ∧
    forTime {timing with sale:=one}=.reached .sale one ∧
    forTime {timing with sale:=one} .named=.reached .obligation (.resolved ⟨314,0⟩) ∧
    forTime {timing with otherLaw:=two}=.reached .supply two ∧
    forTime {timing with otherLaw:=.unknown}=.reached .supply .unknown ∧
    forTime {timing with code:=one,otherLaw:=two}=.reached .supply (.competing ⟨1,5⟩ ⟨2,6⟩) ∧
    forTime {timing with code:=one,otherLaw:=one}=.reached .supply one ∧
    forTime {timing with contract:=.excluded}=.reached .contract .excluded := by
  repeat' first | apply And.intro | rfl

def alternate (a : Finding) (t := Finding.missing) : File :=
  {base with law:=fun i => if i=.parts then {levels i with similar:=a,transaction:=t} else levels i}
def proposed : Proposal := ⟨b,.parts,9,{b with units:=2},fun _ => .yes⟩
theorem restraint :
    consult (alternate one) .parts=.reached .similar one ∧
    consult (alternate .unknown) .parts=.reached .similar .unknown ∧
    consult (alternate one two) .parts=.reached .transaction two ∧
    justified (alternate one) .parts proposed=false ∧
    justified (alternate .unknown) .parts proposed=false ∧
    justified base .parts proposed=true ∧
    justified base .parts {proposed with result:={proposed.result with creditor:=21}}=false ∧
    justified base .parts {proposed with result:={proposed.result with units:=3}}=false ∧
    justified base .parts {proposed with question:=.place}=false ∧
    justified base .parts {proposed with support:=fun f => if f=.fairness then .unknown else .yes}=false ∧
    justified base .parts {proposed with support:=fun f => if f=.meaning then .conflict else .yes}=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Priority.LastStep.Tests
