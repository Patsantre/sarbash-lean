import Dogma.DefencePleading
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace Dogma.Plural.Defence.Pleading
theorem ownDeception (f t p k w s) (proof : w=.yes ∨ w=.no)
    (ref : Frame f) (payer : p∈f.group.payers.ids) (holder : k∈f.group.holders.ids) :
    owns f t p ⟨f.key,f.deal,k,s,.deceit p (w==Evidence.yes)⟩=true ↔
    invocable p ⟨f,k,s,.deception p w⟩=true ∧
      proofAt t (.deception p w)=.yes := by
  have ok := (endpoints ..).mpr ⟨payer,holder⟩
  rcases proof with rfl|rfl <;> cases s <;>
    simp [owns,invocable,proofAt,ground,valid,personal,ok,frame_iff,ref]

namespace Tests
open Defence.Trials (onlyOne)
def writ (f : File) (p : Person) : Suit := ⟨53,f.deal,⟨4,1⟩,⟨f,20,p,100⟩⟩
def answer (s : Suit) (v : Basis) (m := Form.objection) (group := Scope.shared) : Reply :=
  ⟨54,s.deal,⟨4,3⟩,⟨s,s.what.defendant,⟨s.what.file,20,group,v⟩,m⟩⟩
def readAt (f : File) (p : Person) (v : Basis) (m := Form.objection) (group := Scope.shared) :=
  let s := writ f p
  check s (answer s v m group) ⟨4,4⟩

theorem sole :
    readAt onlyOne 10 (.immature ⟨4,2⟩)=some (.evaluate .yes) ∧
    readAt onlyOne 10 (.immature ⟨4,1⟩)=some (.evaluate .no) ∧
    readAt onlyOne 10 (.condition .no)=some (.evaluate .yes) ∧
    readAt onlyOne 10 (.condition .unknown)=some (.evaluate .unknown) ∧
    readAt onlyOne 10 (.invalid .conflict)=some (.evaluate .conflict) ∧
    readAt onlyOne 10 (.additional 58 .yes)=some (.evaluate .yes) ∧
    readAt onlyOne 10 (.additional 58 .yes) .objection (.parties [11])=some .excluded ∧
    readAt onlyOne 11 (.invalid .yes)=none := by decide

theorem commonOrPrivate :
    readAt trio 10 (.additional 60 .yes)=some (.evaluate .yes) ∧
    readAt trio 11 (.additional 60 .yes)=some (.evaluate .yes) ∧
    readAt trio 12 (.additional 60 .yes)=some (.evaluate .yes) ∧
    readAt trio 11 (.additional 60 .yes) .objection (.parties [10,12])=some .excluded ∧
    readAt house 11 (.deception 10 .yes) .counterclaim=some .excluded ∧
    readAt house 11 (.deception 10 .unknown) .counterclaim=some .excluded ∧
    readAt house 11 (.deception 10 .yes)=some .excluded ∧
    readAt house 11 (.deception 11 .unknown) .counterclaim=some (.evaluate .unknown) ∧
    readAt house 11 (.deception 11 .no)=some (.evaluate .no) ∧
    readAt house 11 (.deception 11 .yes)=some (.evaluate .yes) := by decide

def s := writ house 11
def r := answer s (.deception 10 .yes) .counterclaim
def test (x : Reply) := check s x ⟨4,4⟩
theorem record :
    test r=some .excluded ∧ test {r with uid:=53}=none ∧
    test {r with time:=⟨4,1⟩}=none ∧ test {r with time:=⟨4,5⟩}=none ∧
    test {r with what:={r.what with suit:={s with uid:=50}}}=none ∧
    test {r with what:={r.what with author:=10}}=none ∧
    test {r with what:={r.what with source:={r.what.source with holder:=21}}}=none ∧
    test {r with what:={r.what with source:={r.what.source with file:={house with key:=8}}}}=none := by decide
end Tests
end Dogma.Plural.Defence.Pleading
