import Dogma.JoinedWorlds
set_option autoImplicit false
namespace Dogma.Joined.Story

def step (n : Nat) : Moment := ⟨11,n⟩
def cash (position amount : Nat) : Item Delivery :=
  ⟨5,41,step position,⟨11,1,2,.money 7,amount⟩⟩
def setoff (n : Nat) (time : Option Moment := some (step 9)) : Item Offset.Statement :=
  ⟨6,41,step 8,⟨1,3,12,11,n,time⟩⟩

def story : Events :=
  {principal:=⟨11,41,7,1,2,100,step 1⟩,security:=⟨13,4,60,step 0,step 20⟩,
   sale:=⟨3,step 2,2,1,3,true,step 3,step 5,.yes⟩,cash:=cash 4 30,
   other:=⟨12,42,2,1,7,20,step 1,step 2,.on (step 4),.yes,.yes⟩,letter:=setoff 20,
   court:=⟨11,13,3,4,step 10,.court,60⟩,closing:=⟨7,1,step 11,.liquidation,.yes,step 11,.unknown⟩,
   noSuccessor:=.yes,observed:=step 15}

def free : Plan := ⟨.could,.free,true⟩
def covered := {free with toward:=.covered}
def lateCash := {story with cash:=cash 6 30}
def partialClaim := {story with court:={story.court with amount:=17}}
def lateClaim := {story with court:={story.court with filed:=step 12}}
def sentOnly := {story with letter:=setoff 20 none}
def afterNotice := {story with other:={story.other with term:=.on (step 6)}}
def symmetric := {afterNotice with other:={afterNotice.other with obligor:=3}}
def atNotice := {story with other:={story.other with term:=.demand,basis:=step 5,arises:=step 5}}
def between := {story with other:={story.other with term:=.missing,basis:=step 2,arises:=step 6}}
def high := {story with other:={story.other with amount:=95},letter:=setoff 95}
def uncertain := {story with other:={story.other with noBar:=.unknown}}
def unproven := {story with sale:={story.sale with title:=.unknown}}
def first : Answer := ⟨3,30,30,70,60,20,20,50,0,50,50,0,50,0,0⟩
def second : Answer := {first with secured:=40,preserved:=40}

def response (f : Events) (p : Plan := free) : Option Answer :=
  if f.gate=.ready && f.other.noBar.allows p.noBar then some (f.calculateUnchecked p) else none

theorem response_iff (f : Events) (p : Plan) (a : Answer) :
    response f p=some a ↔ (p,a) ∈ f.rows := by
  rw [f.exact_rows,←f.supported]
  unfold response
  cases h : f.gate <;> cases f.other.noBar.allows p.noBar <;> simp
  exact f.exact (f.supported.mp h) p a

end Dogma.Joined.Story
