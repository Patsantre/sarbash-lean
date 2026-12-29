import Dogma.BankLeavesForce
import Dogma.GuaranteeRelianceTests
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
namespace Dogma.Guarantee.BankLeaves.Tests
open Certificate (Paper)
open Obligations.IndependentGuarantee (Medium)
open Obligations.IndependentGuarantee.Commencement (Entry)

def atExit : Moment := ⟨4,2⟩
def mode (p : Paper) (m : Medium) :=
  {p with text:={p.text with writing:={p.text.writing with medium:=m}}}
def original := Reliance.copy Reliance.Trial.issued
def less := Reliance.copy Reliance.Trial.smaller
def electronic := mode original .electronic
def fresh := {original with text:={original.text with validity:=some ⟨.dated 6,.dated 20⟩}}
def agreed := {original with text:={original.text with validity:=some ⟨.writtenAcceptance,.dated 20⟩}}
def issue (p : Paper := original) (u : Person := 7) (hand := true) : Act :=
  ⟨bank.issued,⟨5,3,u,⟨4,2⟩,if hand then .handedOver else .dispatched,true⟩,[7],
    [p],[Issuance.sealed p],.yes,.yes⟩
def record := issue original
def usual : Setting := ⟨none,none,.unknown,.unknown,.yes,.yes,none⟩
def time (xs : List (Entry Key Person)) : Act.TimeData :=
  ⟨{sentOn:=none,observed:=silent},xs,22,fun _ _=>true⟩
def value (x : Act) (s := Reading.appointed) (t := atExit) (xs := ([] : List (Entry Key Person))) :=
  (x.rely s t (time xs)).map Prod.snd

theorem address :
    value record .parties=none ∧ value record .appointed ⟨4,1⟩=none ∧
    value record=some (.measured (.nominal 100)) ∧
    value (issue original 1 false) .parties=some (.measured (.nominal 100)) ∧
    value (issue original 2) .parties=some (.measured (.nominal 100)) ∧
    value (issue original 8)=none ∧
    value (issue original 8) .handToAnother=some (.measured (.nominal 100)) ∧
    value (issue original 8 false) .handToAnother=none ∧
    value (issue original 3) .handToAnother=none ∧
    value {record with closed:=.unknown}=none ∧
    value {record with step:={record.step with verified:=false}}=none := by
  repeat' first | apply And.intro | rfl

def contrary := {record with copies:=[original,less],proof:=[Issuance.sealed original,Issuance.sealed less]}
theorem collision :
    value contrary=none ∧ value {contrary with copies:=[less,original]}=none ∧
    value {contrary with copies:=[original,original]}=some (.measured (.nominal 100)) ∧
    value {contrary with copies:=[less]}=some (.measured (.nominal 90)) ∧
    value {record with copies:=[less]}=none ∧
    value {record with step:={record.step with action:=.prepared}}=none ∧
    value record .appointed ⟨5,1⟩ [(issue less 1).step]=some (.measured (.nominal 100)) := by
  repeat' first | apply And.intro | rfl

def actAt (p : Paper) (a : Setting := usual) :=
  (issue p).conclude .appointed atExit a
theorem interest :
    actAt original=some ⟨[3],original,some 1⟩ ∧
    actAt electronic=some ⟨[3],electronic,some 1⟩ ∧
    actAt (mode original .oral)=none ∧
    actAt electronic {usual with assent:=.no,advance:=some less,pact:=some less,laterDraft:=some less}=
      some ⟨[3],electronic,some 1⟩ ∧
    actAt original {usual with interest:=.yes}=some ⟨[3],original,some 1⟩ ∧
    actAt original {usual with interest:=.no}=none ∧
    actAt original {usual with interest:=.conflict}=none ∧
    actAt original {usual with voluntary:=.unknown}=none ∧
    actAt original {usual with aim:=.no}=none ∧
    value (issue electronic)=some (.measured (.nominal 100)) := by
  repeat' first | apply And.intro | rfl

def yes : Entry Key Person := ⟨5,1,3,⟨5,3⟩,.acceptanceDelivered true,true⟩
theorem clock :
    (issue fresh).left .appointed atExit=some fresh ∧
    value (issue fresh) .appointed ⟨5,3⟩=some (.measured .outside) ∧
    value (issue fresh) .appointed ⟨6,0⟩=some (.measured (.nominal 100)) ∧
    actAt agreed=some ⟨[3],agreed,some 1⟩ ∧
    value (issue agreed) .appointed ⟨5,3⟩ []=some (.measured .outside) ∧
    value (issue agreed) .appointed ⟨5,2⟩ [yes]=some (.measured .outside) ∧
    value (issue agreed) .appointed ⟨5,3⟩ [yes]=some (.measured (.nominal 100)) ∧
    value (issue agreed) .appointed ⟨5,3⟩ [{yes with sender:=2}]=some (.measured .outside) := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.BankLeaves.Tests
