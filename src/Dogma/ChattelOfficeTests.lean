import Dogma.ChattelHandover
import Dogma.WorkOrThingTests
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Redress.Chattel.Office.Tests
open Trials (a f late req)
open Replacement.Action.Tests (contract ready)

def u (n : Nat) := Moment.mk 10 n
def writ (x : Claim) : Writ :=
  ⟨30,u 0,u 1,true,20,x.debt,x.thing,x.terms,x.title,.creation,none⟩
def w := writ a
def obtainRecord : Record := ⟨30,6,81,20,2,20,6,.owner,true,false⟩
def grantRecord : Record := ⟨30,6,81,20,20,6,6,.owner,true,false⟩
def outEvent (p : Record) : Item Change := ⟨32,4,u 2,.move p⟩
def inEvent (p : Record) : Item Change := ⟨34,4,u 3,.move p⟩
def out := outEvent obtainRecord
def got := inEvent grantRecord
def both := [out,got]
def question (xs := both) (n := 3) (v := w) (r := req a) :=
  enforce .property (contract a false) f [a,late] a r .pending .debtor none v xs (u n)
def received := some Stage.received

theorem sequence :
    question []=some .ordered ∧ question both 0=some .ordered ∧
    question both 1=some .ordered ∧ question both 2=some .held ∧
    question both 3=received ∧ question [out]=some .held ∧ question [got]=none ∧
    question [got,out]=none ∧
    question [out,{got with uid:=32}]=none ∧
    question [out,{got with time:=u 2}]=none ∧
    question [{out with time:=u 1},got]=none ∧
    question [{out with uid:=30},got]=none ∧
    question [out,{got with deal:=5}]=none ∧
    question (both++[{got with uid:=40,time:=u 4}])=received ∧
    question (both++[{got with uid:=40,time:=u 4}]) 4=none := by
  repeat' first | apply And.intro | rfl

def taking (p : Record) := question [outEvent p,got]
def delivery (p : Record) := question [out,inEvent p]
theorem original :
    taking {obtainRecord with outOf:=3}=none ∧
    taking {obtainRecord with docket:=8}=none ∧
    taking {obtainRecord with rightsProtected:=false}=none ∧
    taking {obtainRecord with personalForce:=true}=none ∧
    taking {obtainRecord with byOfficer:=21}=none ∧
    delivery {grantRecord with debt:=8}=none ∧
    delivery {grantRecord with item:=82}=none ∧
    delivery {grantRecord with into:=7}=none ∧
    delivery {grantRecord with outOf:=2}=none ∧
    delivery {grantRecord with terms:=88}=none ∧
    delivery {grantRecord with title:=.rent}=none ∧
    delivery {grantRecord with personalForce:=true}=none ∧
    delivery {grantRecord with rightsProtected:=false}=none := by
  repeat' first | apply And.intro | rfl

def application (v : Writ) := question both 3 v
def closes (n : Nat) := {req a with suit:={(req a).suit with closed:=some (u n)}}
theorem mandate :
    application {w with effective:=u 2}=none ∧
    application {w with authority:=false}=none ∧
    application {w with official:=6}=none ∧
    application {w with obligation:=late.debt}=none ∧
    application {w with terms:=7}=none ∧
    application {w with ground:=.suit}=none ∧
    application {w with stay:=some (u 3)}=none ∧
    application {w with stay:=some (u 4)}=received ∧
    question both 3 w {req a with safeguarded:=false}=none ∧
    question both 3 w (closes 3)=none ∧
    question both 3 w (closes 4)=received ∧
    question both 2 w (closes 3)=some .held ∧
    enforce .property (contract a true) f [a] a (req a) .pending .debtor none w both (u 3)=none ∧
    enforce .property (contract a true) f [a] a (req a) .pending .debtor
      (some ready) w both (u 3)=received := by
  repeat' first | apply And.intro | rfl

def change (title : Replacement.Title) : Item Change :=
  ⟨24,5,u 1,.alienated ⟨81,2,9,title,true⟩⟩

theorem third :
    question [change .owner]=some .unavailable ∧
    question [change .economic]=some .unavailable ∧
    question [change .operational]=some .unavailable ∧
    question [change .rent]=none ∧
    question [change .owner,out,got]=none ∧
    question [change .owner,got]=none ∧
    question [change .owner,out,got] 1=some .unavailable ∧
    enforce .property (contract late false) f [a,late] late (req late)
      .pending .debtor none (writ late) [] (u 3)=none ∧
    enforce .property (contract a false) f [a] a (req a) .pending
      (.acquired 9 .owner true) none w both (u 3)=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Chattel.Office.Tests
