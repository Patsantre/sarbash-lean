import Dogma.OrderIntegrity
set_option autoImplicit false
namespace Dogma.Redress.Actors.Dated
theorem identified (c v a l p b)
    (h : costOf c (.quality v) a l p=some b) : a.act=.transfer c.frame.proposal :=
  ((supported ..).mp h).1.1

theorem noOtherTransfer (c e v u a l z p r b y)
    (h : costOf c (.quality v) a l p=some b)
    (k : costOf e (.quality u) a z r=some y) :
    c.frame.proposal.uid=e.frame.proposal.uid ∧
    c.frame.proposal.what.giver=e.frame.proposal.what.giver ∧
    c.frame.proposal.time=e.frame.proposal.time := by
  have eq := (identified _ _ _ _ _ _ h).symm.trans (identified _ _ _ _ _ _ k)
  rw [Act.transfer.inj eq]
  exact ⟨rfl,rfl,rfl⟩

theorem ordered (c e a l p b)
    (h : costOf c (.omission e) a l p=some b) : a.act=.failure e.order e.performer :=
  ((supported ..).mp h).1.1

def swap (id p : Nat) :=
  let f := Defects.work.frame
  let x := {f.proposal with uid:=id,what:={f.proposal.what with giver:=p}}
  let y := Actor.instruction true false
  {Defects.work with frame:={f with proposal:=x,directions:=[{y with what:={y.what with performer:=p}}]}}
def submit (c : Defects.Case) (source := Defects.work) (defendant := 10) :=
  recovered c (.quality .context) defendant (proof source (.quality .context) defendant)

theorem swapped :
    submit Defects.work=some 40 ∧ submit (swap 9 30)=none ∧
    submit (swap 8 31)=none ∧ submit (swap 9 31)=none ∧
    submit (swap 9 31) (swap 9 31)=some 40 ∧
    submit Actor.Trials.lost Actor.Trials.lost 30=none ∧
    submit Actor.Trials.doubled Actor.Trials.doubled 30=none ∧
    recovered failure subject 10 (proof failure (.omission {appointment with order:=8}) 10)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Actors.Dated
