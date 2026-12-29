import Dogma.GuaranteeReservedFile
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
namespace Dogma.Guarantee.Revision.Reserved.Trial
def dispatch : Intake.Dispatch := ⟨bank,bankDoc.presentation,Sent.send .dispatched 1,.prohibited,none⟩
def file (rs : List Rule) :=
  let x : Docket := ⟨dispatch,.paper,rs,[]⟩
  {x with marks:=[Issuance.sealed (paper x)]}
def ask (x : Docket) (a : Edit) (m : Carrier := .paper) (c : Option Key := none) :
    Initiative := ⟨paper x,8,3,1,a,⟨13,2⟩,m,c⟩

def reply (p : Initiative) : Answer := ⟨p,true,letter⟩
def cut : Moment := ⟨14,2⟩
def signed (rs : List Rule) (a : Edit) (m : Carrier := .paper) (c : Option Key := none)
    (v : FormReading := .writing) :=
  let x := file rs
  let p := ask x a m c
  check v x p 100 [9] [reply p] cut
def rev : Rule := {scope:=.revoke,condition:=some 9,withAssent:=true}
def lower : Rule := {scope:=.reduceFixed,form:=some .oral}
def via : Rule := {scope:=.changeExpiry,form:=some (.specified .electronic 8)}
theorem forms :
    signed [] .cancel=false ∧ signed [] (.set 50)=false ∧
    signed [rev] .cancel=true ∧ signed [rev] .cancel .oral=false ∧
    signed [rev,lower] .cancel .oral=false ∧
    signed [rev,lower] (.set 50) .oral=true ∧
    signed [rev,lower] (.set 50)=false ∧
    signed [rev,lower] (.set 100) .oral=false ∧
    signed [rev] .cancel .electronic=true ∧
    signed [rev] .cancel .electronic none .sameMedium=false ∧
    signed [via] (.expiry 19) .electronic (some 8)=true ∧
    signed [via] (.expiry 19) .paper (some 8)=false ∧
    signed [via] (.expiry 19) .electronic (some 7)=false := by
  repeat' first | apply And.intro | rfl

def x := file [rev]
def p := ask x .cancel
def read (cs : List Answer) (t := cut) (es := [9]) := check .writing x p 100 es cs t

theorem liberty :
    read []=false ∧ read [{reply p with accepts:=false}]=false ∧
    read [reply p] ⟨14,1⟩=false ∧ read [reply p]=true ∧
    read [reply p] cut []=false ∧
    read [reply {p with medium:=.electronic}]=false ∧
    read [reply {p with change:=.set 75}]=false ∧
    read [{reply p with letter:={letter with signer:=2}}]=false ∧
    read [{reply p with letter:={letter with to:=2}}]=false ∧
    check .writing {x with marks:=(file []).marks} p 100 [9] [reply p] cut=false ∧
    check .writing (file []) p 100 [9] [reply p] cut=false ∧
    check .writing x p 101 [9] [reply p] cut=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Revision.Reserved.Trial
