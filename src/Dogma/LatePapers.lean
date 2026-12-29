import Dogma.LateRegister
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
namespace Dogma.Redress.Delay.Register.Cases
open Fault.Trials (day)
open Delay.Trials (sale side history loss fault left)

def one : Request := ⟨21,0,⟨7,0⟩,⟨1,4,3,side 0,true,⟨sale,day 7,day 2,.yes⟩,some 7⟩⟩
def two : Request := ⟨22,0,⟨7,1⟩,{one.what with portion:=side 1}⟩
def demand := {one with what:={one.what with refuses:=false}}
def basis := history 2 5 8
def damage : Showing := ⟨(fault 2 false).breach,side 0,loss true,day 8,.yes,some 21⟩
def more : Showing := {damage with portion:=side 1,loss:={loss true with id:=8,units:=10},byNotice:=some 22}
def matter : File := ⟨day 8,fault 2 false,.attached,.delay,[damage,more]⟩
def see (m es) :=
  (report m basis es).map fun r => (left r.1,r.2.map Bond.units)
def further := {two with what:={two.what with invokes:=some 8}}

theorem boundaries :
    see matter [one]=some (1,[40]) ∧
    see matter [two]=some (1,[]) ∧
    see matter [one,one]=none ∧
    see matter [one,{two with uid:=21}]=none ∧
    see matter [one,{two with time:=one.time}]=none ∧
    see matter [two,one]=none ∧
    see matter [one,{two with time:=day 9,uid:=21}]=some (1,[40]) ∧
    see matter [one,two]=some (0,[40]) ∧
    see matter [one,{two with what:=one.what}]=some (1,[40]) ∧
    see matter [one,further]=some (0,[40,10]) ∧
    see matter [one,{further with what:={further.what with debtor:=4}}]=some (1,[40]) ∧
    see matter [one,{further with what:={further.what with creditor:=9}}]=some (1,[40]) ∧
    see matter [one,{further with deal:=7}]=some (1,[40]) ∧
    see matter [one,{further with what:={further.what with obligation:=8}}]=some (1,[40]) := by
  repeat' first | apply And.intro | rfl

theorem evidence :
    let foreignPart := {damage with portion:=side 1}
    let earlier := {damage with incident:=(fault 1 false).breach}
    let wrong := {matter with incident:={matter.incident with wrongful:=⟨day 1,.yes⟩}}
    see {matter with papers:=[foreignPart]} [one]=some (1,[]) ∧
    see {matter with papers:=[earlier]} [one]=some (1,[]) ∧
    see {matter with papers:=[damage,foreignPart,more]} [one,two]=some (0,[]) ∧
    see {matter with papers:=[damage,foreignPart,more]} [one,further]=some (0,[10]) ∧
    see {matter with papers:=[damage,{foreignPart with known:=day 9}]} [one]=some (1,[40]) ∧
    see {matter with papers:=[{damage with known:=day 7}]} [one]=some (1,[]) ∧
    see wrong [one,further]=some (0,[]) ∧
    see matter [demand]=some (2,[]) ∧
    see {matter with scope:=.autonomous} [demand]=some (2,[40]) ∧
    see {matter with scope:=.autonomous} [demand,{one with uid:=29,time:=⟨7,1⟩}]=some (1,[40]) ∧
    see {matter with scope:=.autonomous,link:=.notice} [demand]=some (2,[]) := by
  intro p e w; repeat' first | apply And.intro | rfl

theorem causation :
    let early := {damage with incident:=(fault 1 false).breach,loss:={loss true with atTime:=day 1}}
    let before := {matter with incident:=fault 1 false,papers:=[early]}
    let separate := {matter with link:=.notice}
    see before [one]=some (1,[40]) ∧
    see {before with link:=.interest} [one]=some (1,[]) ∧
    see {before with link:=.notice} [one]=some (1,[]) ∧
    see {matter with link:=.interest} [one]=some (1,[40]) ∧
    see {matter with link:=.interest,papers:=[{damage with byLossOfInterest:=.unknown}]} [one]=some (1,[]) ∧
    see separate [one,further]=some (0,[40,10]) ∧
    see separate [{one with uid:=23},further]=some (0,[10]) ∧
    see {separate with papers:=[{damage with byNotice:=none}]} [one]=some (1,[]) := by
  intro e b s; repeat' first | apply And.intro | rfl
end Dogma.Redress.Delay.Register.Cases
