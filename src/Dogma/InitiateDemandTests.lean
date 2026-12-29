import Dogma.InitiateDemand
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Dogma.DefaultTime.Initiative.Tests
open DemandTime Redress Redress.RemainingCredit.Trials

def f : File := ⟨c,blank,⟨4,9⟩,[],true⟩
def request (d : Nat) := sent 17 d 10 none
def initiative (s : Silence) (r : File) (v:=Clock.presentation) :=
  power s v r notice.time
def closed : Item Delivery :=
  {forty with uid:=13,time:=⟨6,1⟩,what:={forty.what with units:=60}}
def paidAt (t : Moment) := {f with c:={c with paid:=[forty,{closed with time:=t}]}}
def stops (a : DemandTime.Source) :=
  initiative .still {f with terms:={blank with excludeInitiative:=some a}}

theorem rival :
    power .still .presentation f ⟨4,9⟩=some false ∧
    initiative .still f=some true ∧
    initiative .still {f with complete:=false}=none ∧
    initiative .withinReasonable {f with requests:=[request 4]}=some false ∧
    initiative .withinReasonable {f with requests:=[{request 5 with time:=⟨5,0⟩}]}=some true ∧
    initiative .still {f with requests:=[{request 5 with time:=⟨5,0⟩}]}=some false ∧
    initiative .still {f with requests:=[request 4]} .receipt=some true ∧
    initiative .still {f with requests:=[request 4]}=some false ∧
    initiative .still {f with requests:=[{request 4 with uid:=8}]}=none ∧
    initiative .still {f with requests:=[{request 6 with uid:=8}]}=some true ∧
    stops .law=some false ∧ stops .terms=some false ∧ stops .act=some false ∧
    stops .habit=some false ∧ stops .nature=some false := by
  repeat' first | apply And.intro | rfl

def strictAt (r : File) (y := notice) (g := missing) :=
  failure .chapterV .still .presentation r y g

theorem recorded :
    initiative .still (paidAt ⟨5,0⟩)=some false ∧
    initiative .still (paidAt ⟨6,1⟩)=some true ∧
    sentByDebtor .still .presentation (paidAt ⟨6,1⟩) notice=true ∧
    strictAt (paidAt ⟨6,1⟩)=false ∧ strictAt f=true ∧
    strictAt {f with c:=unable}=false ∧
    failure .simple .still .presentation {f with c:=unable} notice missing=true ∧
    strictAt f {notice with uid:=8}=false ∧
    strictAt f {notice with what:={notice.what with received:=none}}=false ∧
    strictAt f {notice with what:={notice.what with received:=some ⟨5,4⟩}}=false ∧
    strictAt f {notice with what:={notice.what with byWhom:=30}}=false ∧
    strictAt {f with c:={c with blocked:=[]}}=false ∧
    strictAt {f with requests:=[{request 6 with uid:=5}]}=false := by
  repeat' first | apply And.intro | rfl

def refuse (n k : Nat) :=
  let e := {offered with act:={offered.act with uid:=k,what:={offered.act.what with units:=n}}}
  let b := {missing with response:=.refusal e true}
  strictAt {f with c:={c with blocked:=[b]}} notice b

def shielded (r : File) (lo : Nat) :=
  (shield .still .presentation r notice missing (fun _ => 0) ⟨5,0⟩ ⟨lo,100⟩ ⟨11,0⟩).map
    (fun z => ForcedUse.amount .status z ⟨10,0⟩)

theorem effect :
    refuse 60 10=true ∧ refuse 59 10=false ∧ refuse 60 5=false ∧
    shielded f 40=some 0 ∧ shielded f 39=none ∧
    shielded (paidAt ⟨6,1⟩) 40=none ∧ shielded {f with c:=unable} 40=none := by
  repeat' first | apply And.intro | rfl
end Dogma.DefaultTime.Initiative.Tests
