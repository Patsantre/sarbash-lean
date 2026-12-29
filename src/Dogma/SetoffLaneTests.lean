import Dogma.SetoffLanePlan
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 24000
namespace Dogma.Offset.Delegated.Terms.Prospect.Draft.Apart.Lane.Examples
def sentAt : Moment := ⟨8,1⟩
def hand : Moment := ⟨10,0⟩
def supply (o : Object) (h : Moment) (q : Nat) : Form :=
  let a : Bond := ⟨71,170,50,.agreement,11,22,.doAct,o,100⟩
  let p : Item Delivery := ⟨51,170,⟨7,1⟩,⟨71,11,22,o,41⟩⟩
  let c : Bond := ⟨91,190,40,.agreement,22,33,.doAct,o,60⟩
  let b := {a with units:=59}
  let e : Item Delivery := ⟨81,170,h,⟨71,33,22,o,q⟩⟩
  let i : Item Actor.Order := ⟨61,170,⟨4,2⟩,⟨11,33,22,71,180,81,true,false⟩⟩
  let t : Foreign.Tender := {frame:=⟨b,e,[],[i]⟩,due:=⟨8,2⟩, partRules:=[⟨.terms,71,some 8,some 58⟩]}
  ⟨a,[p],{b:=b,term:=.missing,fungible:=true},{b:=c,term:=.on ⟨8,0⟩,fungible:=true},
    some t,171,170,sentAt,33,22,91,71⟩

def moneyForm := supply (.money 3) ⟨8,0⟩ 58
def plan58 : Plan := ⟨.order,⟨1,2,41,58⟩⟩
def atCut (f : Form) (q : Nat) (k cut : Moment) :=
  records {} .part (delivered (text f q) k) cut

def add (x : Item Actor.Order) : Form :=
  let ts := moneyForm.delegated.map fun t =>
    {t with frame:={t.frame with directions:=t.frame.directions++[x]}}
  {moneyForm with delegated:=ts,planned:=⟨8,2⟩}
def proper : Item Actor.Order := ⟨62,170,⟨8,1⟩,⟨11,33,22,71,280,82,true,false⟩⟩
def other : Item Actor.Order := ⟨62,270,⟨8,1⟩,⟨11,44,55,72,280,82,true,false⟩⟩
def altered (f : Actor.Order → Actor.Order) := add {proper with what:=f proper.what}
def judged (f : Form) := select {} .part f 58

theorem narrow :
    Apart.select {} .part (add other) 58=[] ∧
    judged (add other)=[plan58] ∧
    judged (add {proper with deal:=270})=[plan58] ∧
    judged (altered fun z => {z with giver:=12})=[plan58] ∧
    judged (altered fun z => {z with performer:=34})=[plan58] ∧
    judged (altered fun z => {z with toWhom:=23})=[plan58] ∧
    judged (altered fun z => {z with debt:=72})=[plan58] ∧
    judged (altered fun z => {z with termsRequire:=false})=[plan58] ∧
    judged (add proper)=[] ∧
    judged (altered fun z => {z with termsRequire:=false,agreed:=true})=[] := by
  repeat' first | apply And.intro | rfl

theorem history :
    judged (add {proper with time:=⟨8,3⟩})=[plan58] ∧
    judged (add {proper with time:=⟨8,2⟩})=[] ∧
    judged (add {proper with time:=⟨8,0⟩})=[] ∧
    judged (add {other with uid:=61})=[] ∧
    judged (add {other with uid:=81})=[] ∧
    judged (add {other with time:=⟨4,1⟩})=[] ∧
    judged {add other with toParty:=23}=[] ∧
    atCut (add other) 58 hand ⟨9,9⟩=[] ∧
    atCut (add other) 58 hand hand=[⟨.order,hand,⟨1,2,41,58⟩⟩] ∧
    atCut (add proper) 58 hand hand=[] ∧
    records {} .part (text (add other) 58) hand=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Offset.Delegated.Terms.Prospect.Draft.Apart.Lane.Examples
