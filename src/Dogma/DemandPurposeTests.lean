import Dogma.DemandPurpose
set_option autoImplicit false
namespace Dogma.Faith.Particular.Purpose.Tests
open Dogma.Guarantee

def envelope : Guarantee.Call.Letter :=
  {guarantee:=8,demand:=5,fromParty:=20,toParty:=30,channel:=.post,
   sent:=⟨3,2⟩,delivery:=.received ⟨3,2⟩,annexes:=[Guarantee.Call.act]}
def filing : Guarantee.Call.Request :=
  {main:=envelope,form:=.signedPaper,subject:=.money 1,requested:=4,ground:=14,bodyStates:=[14]}
def mark : Review.Appearance := ⟨7,5,8,false,true,true,true,true,2,none,0⟩
def folder : Record := ⟨protection,filing,[mark],[paid],⟨3,4⟩⟩
def terms : Quality.Order := ⟨Dogma.Origin.b,⟨3,1⟩,[⟨.term,7⟩,⟨.law,7⟩]⟩
def event : Quality.Event := ⟨paid,7,true⟩
def blame := (Account.mk 4 0 0,false,true)
def neutral := (Account.mk 4 0 0,false,false)
def own (p : Guarantee.Call.Letter) :=
  outcomes {folder with packet:={filing with main:=p}} .illustration

theorem simultaneous :
    one folder terms event .illustration=[blame] ∧
    one folder terms event (.evidence .unknown)=[neutral,blame] ∧
    one folder terms event (.evidence .no)=[neutral] ∧
    one folder terms event (.evidence .conflict)=[] ∧
    one folder terms {event with received:=false} .illustration=[] ∧
    one folder {terms with atPlace:=[⟨.term,7⟩,⟨.law,8⟩]} event .illustration=[] ∧
    one folder {terms with due:=⟨3,0⟩} event .illustration=[] := by
  repeat' first | apply And.intro | rfl

theorem packet :
    own {envelope with fromParty:=21}=[] ∧
    own {envelope with toParty:=31}=[] ∧
    own {envelope with guarantee:=9}=[] ∧
    own {envelope with demand:=4}=[] ∧
    own {envelope with delivery:=.received ⟨3,3⟩}=[] ∧
    own {envelope with annexes:=[{Guarantee.Call.act with form:=.copy}]}=[] ∧
    outcomes {folder with marks:=[{mark with demand:=6}]} .illustration=[] ∧
    outcomes {folder with marks:=[{mark with actual:=some false}]} .illustration=[blame] ∧
    outcomes {folder with packet:={filing with requested:=3}} .illustration=[] ∧
    outcomes {folder with cover:={protection with secured:={Dogma.Origin.b with key:=6}}}
      .illustration=[] := by
  repeat' first | apply And.intro | rfl

def parts (q : Item Delivery) := outcomes {folder with history:=[first,q]} .illustration
theorem order :
    parts half=[blame] ∧
    parts {half with time:=⟨3,2⟩}=[] ∧
    parts {half with time:=⟨3,3⟩}=[(⟨2,2,0⟩,false,false)] ∧
    parts {half with what:={half.what with recipient:=21}}=[(⟨2,2,0⟩,false,false)] ∧
    parts {half with what:={half.what with giver:=11}}=[(⟨2,2,0⟩,false,false)] ∧
    parts {half with what:={half.what with forKey:=6}}=[(⟨2,2,0⟩,false,false)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Faith.Particular.Purpose.Tests
