import Dogma.RemedyAvailability
import Dogma.ChattelTrials
import Dogma.FaultTrials
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 11500000
namespace Dogma.Redress.Remedies.Tests
open Chattel.Trials (a f req harm)
open Forfeit Forfeit.Law
open Obligations.Penalty (Tariff)
def start : Moment := ⟨8,2⟩
def finding : Fault.Finding := ⟨⟨9,1⟩,.yes⟩
def violation := {Fault.Trials.file true finding finding 10 with
  breach:=⟨a.debt,start,.missing⟩,wrongful:=finding}
def paper (b : Bond) : Writing.Offer :=
  ⟨⟨2,true⟩,⟨6,true⟩,[(b,.delay)],.signed,.signed,true,⟨3,0,none⟩,true⟩
def enact (b : Bond) : Statute := ⟨b,.delay,⟨4,0,none⟩,.no⟩
def page (s : Option Statute) (o : Option Writing.Offer) : Forfeit.Law.File.Page :=
  ⟨.author,⟨s,o,.established,⟨6,3⟩,none,1⟩,⟨a.debt,a.due,[],[]⟩,⟨violation,1,true⟩,f.cut⟩
def data : Case := ⟨f,[a],a,req a,.debtor,page none none,harm,.independent⟩
def view (c : Case) := (examine c).map fun r =>
  (r.damages.map Bond.units,r.seizure.isSome,r.statutory.map (·.tariff.fine),r.agreed.map (·.tariff.fine))
def generic := {a with individual:=false}
def series := {data with rows:=[generic],subject:=generic,request:=req generic}
def wrong := {a.debt with key:=7}

theorem four :
    view data=some (some 7,true,none,none) ∧
    view series=some (some 7,false,none,none) ∧
    view {data with loss:={harm with victim:=7}}=some (none,true,none,none) ∧
    view {series with loss:={harm with victim:=7}}=some (none,false,none,none) ∧
    view {data with kind:=.value}=some (none,true,none,none) ∧
    view {data with loss:={harm with linked:=false}}=some (none,true,none,none) ∧
    view {data with request:={req a with terms:=7}}=some (some 7,false,none,none) ∧
    view {data with subject:={a with debt:=wrong}}=none := by
  repeat' first | apply And.intro | rfl

theorem sources :
    view {data with page:=page (some (enact a.debt)) none}=some (some 7,true,some 4,none) ∧
    view {data with page:=page none (some (paper a.debt))}=some (some 7,true,none,some 3) ∧
    view {data with page:=page (some (enact wrong)) (some (paper wrong))}=
      some (some 7,true,none,none) ∧
    view {series with page:=page none (some (paper a.debt))}=some (some 7,false,none,some 3) ∧
    view {data with page:={data.page with asOf:=⟨10,1⟩}}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Remedies.Tests
