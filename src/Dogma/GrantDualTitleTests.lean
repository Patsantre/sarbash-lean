import Dogma.GrantDualTitleResult
import Dogma.SoloGrantTests

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Dogma.GrantDualTitle.Tests
open SoloGrant (Record Answer Presentation)
open SoloGrant.Tests (solo grant proposal receipt)



def other : Bond := {solo with key := 62, object := .thing 34}
def price : Bond :=
  {solo with key := 63, debtor := 22, creditor := 11, object := .money 1, units := 100}
def first : Record := ⟨solo,.ownership,6⟩
def second : Record := ⟨other,.atAgreement,6⟩
def paper : Text := ⟨first,second⟩
def stamp (i : Nat) : Moment := ⟨3,i⟩
def hand33 : Presentation := ⟨{receipt.event with time := stamp 4},true⟩
def hand34 (i : Nat) : Presentation :=
  ⟨⟨104,77,stamp i,⟨62,11,22,.thing 34,1⟩⟩,true⟩
def x := grant .ownership 1
def delay (i : Nat) (accepted : Bool) :=
  {x with items := [proposal,{hand33 with taken := accepted}], asOf := stamp i}
def bundle (w : Text) : File :=
  ⟨w,[w],x.parties,x.signed,x.owner,[proposal,hand33,hand34 5],x.complete⟩
def exampleFile := bundle paper
def readAt (f : File) (i : Nat) := inspect f (stamp i) 33 34

def open33 : Answer := ⟨solo,0,true,11⟩
def open34 : Answer := ⟨other,0,true,22⟩
def done33 : Answer := ⟨solo,1,false,22⟩
def done34 : Answer := ⟨other,1,false,22⟩


theorem oldAndChanged :
    SoloGrant.inspect {x with file := [first,second]} 33 = none ∧
    SoloGrant.inspect (delay 3 true) 33 = some open33 ∧
    SoloGrant.inspect (delay 4 true) 33 = some done33 ∧
    SoloGrant.inspect (delay 4 false) 33 = some open33 ∧
    ∀ c k a, SoloGrant.inspect c k = some a →
      SoloGrant.creates c solo = true → SoloGrant.creates c other ≠ true := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro c k a ok p q
  have eq := SoloGrant.sole ((SoloGrant.one ..).mp ok).1
  have bad : (61 : Nat) = 62 := congrArg Bond.key (((eq _).mp p).trans ((eq _).mp q).symm)
  contradiction

theorem twoObligations :
    creates exampleFile (stamp 1) 33 34 solo = true ∧
    creates exampleFile (stamp 1) 33 34 other = true ∧
    creates exampleFile (stamp 1) 33 34 price = false ∧
    readAt exampleFile 0 = none ∧
    readAt exampleFile 1 = some (open33,open34) ∧
    readAt exampleFile 2 = some (open33,open34) ∧
    readAt exampleFile 3 = some (open33,open34) ∧
    readAt exampleFile 4 = some (done33,open34) ∧
    readAt exampleFile 5 = some (done33,done34) := by
  repeat' first | apply And.intro | rfl

theorem commonFacts :
    Signed exampleFile (stamp 5) 33 34 ∧ Ledger exampleFile (stamp 5) ∧
    Handed exampleFile (stamp 5) solo ∧ Handed exampleFile (stamp 5) other ∧
    readAt exampleFile 1 = some (open33,open34) ∧ readAt exampleFile 5 = some (done33,done34) := by
  have g := (formed_iff exampleFile (stamp 5) 33 34).mp (by rfl)
  have h := (valid_iff exampleFile (stamp 5)).mp (by rfl)
  have a : Handed exampleFile (stamp 5) solo :=
    ⟨hand33,by decide,rfl,rfl,(direct_iff ..).mp rfl⟩
  have b : Handed exampleFile (stamp 5) other :=
    ⟨hand34 5,by decide,rfl,rfl,(direct_iff ..).mp rfl⟩
  exact ⟨g,h,a,b,bothEnds g h rfl rfl a b⟩

def reverseOrder := {exampleFile with items := [proposal,hand34 3,hand33]}
def offered := {exampleFile with items := [proposal,{hand33 with taken := false},hand34 5]}
def usual : Text := ⟨first,{second with clause := .ownership}⟩

theorem contrasts :
    readAt reverseOrder 3 = some (open33,done34) ∧
    readAt reverseOrder 4 = some (done33,done34) ∧
    readAt offered 4 = some (open33,open34) ∧
    readAt offered 5 = some (open33,done34) ∧
    readAt (bundle usual) 1 = some (open33,⟨other,0,true,11⟩) ∧
    readAt (bundle usual) 4 = some (done33,⟨other,0,true,11⟩) ∧
    readAt (bundle usual) 5 = some (done33,done34) := by
  repeat' first | apply And.intro | rfl

theorem currentAtFour :
    ¬ Outstanding.Current solo (stamp 4) (taken exampleFile (stamp 4)) (SoloGrant.request solo) ∧
    Outstanding.Current other (stamp 4) (taken exampleFile (stamp 4)) (SoloGrant.request other) := by
  obtain ⟨_,_,a,b⟩ := (inspect_iff exampleFile (stamp 4) 33 34 done33 open34).mp (by rfl)
  exact ⟨fun g => Bool.false_ne_true (a.2.2.1.mpr g),b.2.2.1.mp rfl⟩



def v7 : Text := ⟨{first with version := 7, clause := .atAgreement},{second with version := 7}⟩
def splitText : Text := ⟨first,v7.second⟩
def twoDrafts := {exampleFile with archive := [usual,v7]}

theorem noSplicing :
    readAt {exampleFile with archive := [paper,v7]} 1 = some (open33,open34) ∧
    readAt twoDrafts 1 = none ∧
    readAt {twoDrafts with text := splitText} 1 = none ∧
    readAt (bundle splitText) 1 = none ∧
    readAt {exampleFile with archive := [paper,usual]} 1 = none ∧
    readAt {exampleFile with archive := [usual,paper]} 1 = none ∧
    readAt {exampleFile with archive := [paper,paper]} 1 = none ∧
    readAt {exampleFile with parties := {x.parties with votes := [⟨11,6⟩,⟨22,7⟩]}} 1 = none := by
  repeat' first | apply And.intro | rfl

def changeTask (b : Bond) := bundle ⟨first,{second with task := b}⟩
theorem integrity :
    inspect (changeTask {other with object := .thing 33}) (stamp 1) 33 33 = none ∧
    readAt (changeTask {other with key := 61}) 1 = none ∧
    readAt (changeTask {other with source := 105}) 1 = none ∧
    readAt (changeTask {other with deal := 78}) 1 = none ∧
    readAt (changeTask price) 1 = none ∧
    readAt {exampleFile with owner := 22} 1 = none ∧
    readAt {exampleFile with complete := false} 5 = none := by
  repeat' first | apply And.intro | rfl

def addReceipt (p : Presentation) (i u : Nat) :=
  {p with event := {p.event with time := stamp i, uid := u}}
def logOf (ps : List Presentation) := {exampleFile with items := ps}
def repeat33 := logOf [hand33,hand34 5,addReceipt hand33 6 105]
def repeat34 := logOf [hand33,hand34 5,addReceipt (hand34 5) 6 105]

theorem attacks :
    readAt repeat33 5 = some (done33,done34) ∧ readAt repeat33 6 = none ∧
    readAt repeat34 6 = none ∧
    readAt (logOf [hand33,addReceipt (hand34 5) 5 103]) 5 = none ∧
    readAt (logOf [hand33,hand34 4]) 5 = none ∧
    readAt (logOf [hand34 5,hand33]) 5 = none ∧
    readAt (logOf [addReceipt hand33 1 103]) 1 = none ∧
    readAt (logOf [addReceipt hand33 4 101]) 4 = none ∧
    readAt (logOf [⟨{hand33.event with what := {hand33.event.what with object := .thing 34}},true⟩]) 4 = none ∧
    readAt (logOf [⟨{hand33.event with what := {hand33.event.what with forKey := 63}},true⟩]) 4 = none ∧
    readAt (logOf [⟨{hand33.event with what := {hand33.event.what with recipient := 23}},false⟩]) 4 = none := by
  repeat' first | apply And.intro | rfl



theorem localCollision :
    let again := addReceipt (hand34 5) 5 103
    let left := {x with items := [hand33], asOf := stamp 5}
    let right := {left with instrument := second, file := [second], items := [again]}
    SoloGrant.inspect left 33 = some done33 ∧
    SoloGrant.inspect right 34 = some done34 ∧
    readAt (logOf [hand33,again]) 5 = none ∧
    readAt (logOf [hand33,hand34 5]) 5 = some (done33,done34) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Dogma.GrantDualTitle.Tests
