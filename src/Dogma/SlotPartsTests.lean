import Dogma.SlotPartsAnswer
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Dogma.Fulfilment.Slots.Parts.Tests


def second : Moment := ⟨2,2⟩
def third : Moment := ⟨3,2⟩
def shifted : Moment := ⟨3,0⟩
def between : Moment := ⟨3,1⟩
def afterAll : Moment := ⟨3,3⟩
def goods : Object := .thing 21
def job : Object := .service 21
def debt (o : Object) : Bond := ⟨17,17,1,.agreement,2,1,.doAct,o,10⟩
def terms (o : Object) : Quality.Order := ⟨debt o,third,[⟨.term,8⟩]⟩
def slot4 : Slot := ⟨4,⟨2,0⟩,second⟩
def slot6 : Slot := ⟨6,⟨3,0⟩,third⟩
def graph (o : Object) : Plan := ⟨terms o,[slot4,slot6]⟩
def act (o : Object) (id : Nat) (u : Moment) (n : Nat) (q := Evidence.yes)
    (got := true) (sender := 2) (receiver := 1) (place := 8) (key := 17) (deal := 17) : Piece :=
  ⟨⟨⟨id,deal,u,⟨key,sender,receiver,o,n⟩⟩,place,got⟩,q⟩
def history (o : Object) (xs : List Piece) : Positive := ⟨terms o,true,true,xs⟩
def four (o : Object) (u : Moment) := act o 11 u 4
def six (o : Object) := act o 12 third 6
def batch (o : Object) (u : Moment) := history o [four o u,six o]
def cert (u : Moment) (r := Evidence.yes) (id := 11) (byWho := 1)
    (key := 17) (deal := 17) (doc := 20) : Reply := ⟨doc,deal,u,⟨byWho,key,id,r⟩⟩
def account (p : Positive) (t : Moment) := balance p.terms.claim t ((delivered p t).map paper)
def splitBatch (u : Moment) := history job [act job 11 ⟨2,0⟩ 1,act job 14 u 3,six job]

def useGraph (p : Positive) (v := Reading.quoted) (ds : List Reply := []) (t := third) :=
  Parts.answer v .alternative p t (graph job) ds
def approvedNow := cert between (id:=14)
def ordinary := some (Basis.proper (debt job))
def accepted := some (Basis.acceptedLate (debt job))

theorem both :
    useGraph (batch job second)=ordinary ∧
    useGraph (splitBatch second)=ordinary ∧
    Slots.answer .quoted .alternative (splitBatch second) third (graph job) []=none ∧
    useGraph (splitBatch shifted)=none ∧
    useGraph (splitBatch shifted) .accepted=none ∧
    useGraph (splitBatch shifted) .accepted [approvedNow]=accepted ∧
    useGraph (splitBatch shifted) .quoted [approvedNow]=none := by decide

theorem proof :
    useGraph (splitBatch shifted) .accepted [approvedNow] between=none ∧
    useGraph (splitBatch shifted) .accepted [cert afterAll (id:=14)]=none ∧
    useGraph (splitBatch shifted) .accepted [cert afterAll (id:=14)] afterAll=accepted ∧
    useGraph (splitBatch shifted) .accepted [cert between (id:=11)]=none ∧
    useGraph (splitBatch shifted) .accepted [cert between (id:=14) (byWho:=5)]=none ∧
    useGraph (splitBatch shifted) .accepted [cert between .unknown (id:=14)]=none ∧
    useGraph (splitBatch shifted) .accepted [approvedNow,approvedNow]=none := by decide

def altered (x : Piece) := history job [act job 11 ⟨2,0⟩ 1,x,six job]
theorem wrong :
    useGraph (altered (act job 14 second 3 (sender:=8)))=none ∧
    useGraph (altered (act job 14 second 3 (place:=17)))=none ∧
    useGraph (altered (act job 14 second 3 (got:=false)))=none ∧
    useGraph (altered (act job 11 second 3))=none ∧
    useGraph (altered (act job 14 second 3 .unknown))=none ∧
    useGraph (history job [act job 11 second 5,act job 12 third 5])=none ∧
    useGraph {(splitBatch second) with allowParts:=false}=none := by decide

end Dogma.Fulfilment.Slots.Parts.Tests
