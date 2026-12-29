import Dogma.FaultGround
import Dogma.ForceBurdenTests
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Dogma.Redress.Fault.Ground

theorem conflict (u v a t g) (ok : Record v a t)
    (f : prevented v a t=true) (w : observed a t=some g) :
    resolve u v a t=.inconsistent ∧ liable (resolve u v a t)=.conflict := by
  simp [result u v a t ok,f,w,responsibility,liable]

theorem excused (u v a t) (ok : Record v a t)
    (f : prevented v a t=true) (w : observed a t=none) (h : effort a t≠.conflict) :
    resolve u v a t=.force ∧ liable (resolve u v a t)=.no := by
  have right : resolve u v a t=.force := by
    rw [result u v a t ok,forceWins]
    exact ⟨h,w,f⟩
  exact ⟨right,by rw [right];rfl⟩

namespace Tests
open Fault.Trials (file day yes no harm missing fire)
def account (b : Bool) (k : Breach) (g : Option Degree) (d := no) : File :=
  let a := file b d d 6
  {a with breach:={a.breach with kind:=k},grade:=g.map (fun z => (day 5,z))}
def see (a : File) (d := day 6) :=
  (resolve .business .text a d,(award .business .text a d harm).map Bond.units,
    Proof.subject .business a d .force)
def person := some (2,day 4)
def merchant := account true .defective none yes
def privateAct := account false .defective none yes
def consumer := {privateAct with facts:={privateAct.facts with businessPerson:=false}}
def assessed (g : Degree) := see (account false .defective (some g))
def official (s : Stored) (g : Degree) (due := day 4) :=
  let a := account false .missing (some g)
  see {a with facts:={a.facts with pickup:=some due,stored:=s}}

theorem grade :
    assessed .simple=(.culpable,some 90,person) ∧
    assessed .gross=(.culpable,some 90,person) ∧
    assessed .deliberate=(.culpable,some 90,person) ∧
    see (account false .missing (some .simple))=(.culpable,some 90,person) ∧
    see (account false .missing none) (day 5)=(.pending,none,person) ∧
    see (account false .missing none)=(.burden,some 90,person) ∧
    see privateAct=(.diligent,none,person) ∧
    see merchant=(.risk,some 90,person) ∧
    see {merchant with facts:={merchant.facts with basis:=.statute 7 .fault}}=(.diligent,none,person) ∧
    see {merchant with facts:={merchant.facts with basis:=.pact 7 .fault}}=(.diligent,none,person) := by
  repeat' first | apply And.intro | rfl

theorem store :
    official .loss .simple=(.below,none,person) ∧
    official .shortage .simple=(.below,none,person) ∧
    official .damage .simple=(.below,none,person) ∧
    official .damage .simple ⟨4,1⟩=(.culpable,some 90,person) ∧
    official .damage .gross=(.culpable,some 90,person) ∧
    official .loss .deliberate=(.culpable,some 90,person) := by
  repeat' first | apply And.intro | rfl

theorem reason :
    see {consumer with events:=[fire 5]}=(.force,none,person) ∧
    see {privateAct with events:=[fire 5]}=(.force,none,person) ∧
    see {merchant with events:=[fire 5]}=(.force,none,person) ∧
    see {merchant with events:=[{fire 5 with makesImpossible:=no}]}=(.risk,some 90,person) ∧
    see {merchant with events:=[{fire 5 with makesImpossible:=missing}]}=(.risk,some 90,person) ∧
    see {merchant with events:=[fire 5],grade:=some (day 4,.simple)}=(.inconsistent,none,person) ∧
    see {merchant with wrongful:=missing}=(.pending,none,none) ∧
    see {merchant with wrongful:=no}=(.lawful,none,none) := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Redress.Fault.Ground
