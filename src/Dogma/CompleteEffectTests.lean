import Dogma.CompleteEffect
set_option autoImplicit false
namespace Dogma.Fulfilment.Tests

def restraint : Bond := ⟨90,4,7,.agreement,1,2,.abstain,.other 8,1⟩
def limit : Moment := ⟨7,5⟩
def event (person subject pos : Nat) (site := 11) : Item CommonFrame.Activity :=
  ⟨31,999,⟨7,pos⟩,⟨person,.other subject,site⟩⟩
def rule (as : List (Item CommonFrame.Activity)) (all := true) : Ban :=
  ⟨.point,⟨7,2⟩,limit,11,all,as⟩
def atEnd (xs : List (Item CommonFrame.Activity)) (all := true) :=
  resolve .alternative limit (.abstain restraint (rule xs all))

theorem noDeed :
    effect .alternative ⟨7,4⟩ (.abstain restraint (rule []))=.noConclusion ∧
    progress restraint (rule []) ⟨7,4⟩=some .stillRunning ∧
    progress restraint (rule [] false) limit=some .incompleteData ∧
    atEnd [] false=none ∧
    atEnd []=some (.kept restraint .point limit) ∧
    atEnd [event 1 8 1]=atEnd [] ∧
    atEnd [event 1 8 2]=none ∧
    atEnd [event 1 8 5]=none ∧
    atEnd [event 1 8 6]=atEnd [] ∧
    progress restraint (rule [event 1 8 4] false) limit=some .violation := by
  decide

theorem actor :
    atEnd [event 3 8 3]=atEnd [] ∧
    atEnd [event 1 9 3]=atEnd [] ∧
    atEnd [event 1 8 3 12]=atEnd [] ∧
    atEnd [event 1 8 3]=none ∧
    progress restraint (rule [event 3 8 2,event 3 8 3]) limit=none ∧
    progress restraint (rule [event 3 8 2,event 3 8 6]) limit=some .completed ∧
    progress restraint (rule [event 1 8 6]) ⟨8,1⟩=some .completed ∧
    progress restraint {rule [event 1 8 6] with clock:=.day} ⟨8,1⟩=some .violation := by
  decide

def demand : Bond := ⟨90,4,7,.agreement,1,2,.doAct,.money 8,100⟩
def item (id pos n : Nat) (toPerson := 2) (place := 11) (got := true) : Piece :=
  ⟨⟨⟨id,4,⟨7,pos⟩,⟨90,1,toPerson,.money 8,n⟩⟩,place,got⟩,.yes⟩
def first := item 11 3 37
def last := item 12 5 63
def parts (xs : List Piece) (allow := true) : Positive :=
  ⟨⟨demand,limit,[⟨.term,11⟩]⟩,allow,true,xs⟩
def act (xs : List Piece) (allow := true) :=
  resolve .alternative limit (.doAct (parts xs allow))

theorem money :
    act [first,last]=some (.full demand) ∧
    effect .alternative ⟨7,4⟩ (.doAct (parts [first,last]))=.noConclusion ∧
    act [first,last] false=none ∧ act [item 11 3 100] false=some (.full demand) ∧
    act [first,item 11 5 63]=none ∧ act [first,item 12 5 63 3]=none ∧
    act [first,item 12 5 63 2 12]=none ∧ act [first,item 12 5 63 2 11 false]=none ∧
    act [first,item 12 5 64]=none ∧ act [first,{last with soundQuality:=.unknown}]=none ∧
    act [item 10 1 39 2 11 false,first,last]=some (.full demand) := by
  decide

theorem acceptedLate :
    effect .alternative Accepted.t (.doAct (one Accepted.Completion.Trials.refusal))=.ended ∧
    effect .alternative Accepted.t (.doAct (one Accepted.delayed))=.noConclusion ∧
    Accepted.State.ended ∈ Accepted.Completion.read (.decision .acceptance) Accepted.delayed Accepted.t ∧
    resolve .alternative limit (.abstain demand (rule []))=none ∧
    effect .alternative limit (.doAct {parts [first,last] with complete:=false})=.noConclusion := by
  decide

end Dogma.Fulfilment.Tests
