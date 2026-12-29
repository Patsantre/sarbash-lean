import Dogma.PriorRecipient

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000
namespace Dogma.Timing.Fixed.Other.Prior.Tests

def debt : Bond := ⟨7,2,5,.agreement,10,20,.doAct,.money 1,100⟩
def term : Term := ⟨.agreement,debt,.days 5 7⟩
def pay (uid pos byP toP amount : Nat) : Item Delivery :=
  ⟨uid,2,⟨5,pos⟩,⟨7,byP,toP,.money 1,amount⟩⟩
def cash := pay 41 2 10 20 40
def order : Item Actor.Order := ⟨50,2,⟨4,9⟩,⟨10,30,20,7,18,9,false,true⟩⟩
def receive : Recipient.Mandate := ⟨68,20,7,2,.period ⟨5,0⟩ ⟨7,10⟩⟩
def record (e : Item Delivery) (xs : List (Item Delivery)) : Record :=
  ⟨debt,[⟨.term,1⟩],xs,true,e,1⟩


def via (e : Item Delivery) (xs : List (Item Delivery))
    (ds : List (Item Actor.Order) := [order])
    (ms : List Recipient.Mandate := [receive]) (due : Moment := ⟨7,9⟩) : Route :=
  let r := record e xs
  let t : Foreign.Tender := {frame:=⟨rest r,e,[],ds⟩,due:=due}
  ⟨r,term,t,⟨rest r,ms,[],false⟩⟩
def response (q : Route) (a : Reply) (power : Bool) : ReplyAct :=
  ⟨q.raw.proposal,q.raw.proposal.what.recipient,a,power⟩
def see (q : Route) (a : Reply := .refused) (power : Bool := true) :=
  Other.inspect .listed q (response q a power)
def late (q : Route) (n : Nat) : List Result := [⟨q.raw.proposal,.order,false,true,n⟩]
def pre := via (pay 60 1 30 68 100) [cash]
def now60 := pay 61 3 30 68 60
def post := via now60 [cash]

def book : Recipient.File := ⟨debt,[receive],[],false⟩
def cash68 := pay 41 2 10 68 40
def old68 := [cash68]
def asPaid := Agency.History.delivered book old68
def repeat100 := pay 62 3 30 68 100

def check (q : Route) (a := Reply.refused) (power := true) (w := Recipient.Reading.author) :=
  decideAt w .listed q (response q a power)
def through68 := via now60 old68
def changed : Recipient.Mandate := {receive with capacity:=.period ⟨5,3⟩ ⟨7,10⟩}
def ended : Recipient.Mandate := {receive with capacity:=.period ⟨5,0⟩ ⟨5,2⟩}

def revoked : Recipient.Mandate := {receive with capacity:=.revoked false false false}
def direct60 := via (pay 61 3 30 20 60) old68 [order] [revoked]
def prior100 := via (pay 60 1 30 68 100) old68

theorem repeat3625 :
    see through68=[] ∧
    see (via repeat100 old68)=late (via repeat100 old68) 100 ∧
    Agency.History.closed .author book old68=true ∧
    (original through68)=book ∧
    check prior100=late prior100 100 ∧
    check through68=late through68 60 ∧
    check through68=check post ∧
    check through68 .received=[⟨now60,.order,true,false,0⟩] ∧
    check through68 .waiting=[⟨now60,.order,false,false,60⟩] ∧
    check (via repeat100 old68)=[] ∧
    check (via (pay 60 2 30 68 60) old68)=[] := by
  repeat' first | apply And.intro | rfl

theorem powers :
    check through68 .refused false=[] ∧
    check through68 .received false=[⟨now60,.order,true,false,0⟩] ∧
    check (via now60 old68 [order] [ended])=[] ∧
    check (via now60 old68 [order] [changed])=[] ∧
    check (via now60 old68 [order] [revoked])=[] ∧
    check direct60=late direct60 60 ∧
    check direct60 (w:=.requireDisplay)=[] ∧
    check (via now60 [cash68,cash68])=[] ∧
    check (via now60 [{cash68 with what:={cash68.what with forKey:=77}}])=[] ∧
    check (via now60 old68 [])=[] ∧
    check {through68 with person:={book with bond:={debt with creditor:=12}}}=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Timing.Fixed.Other.Prior.Tests
