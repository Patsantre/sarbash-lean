import Dogma.ActualPosting
set_option autoImplicit false
namespace Dogma.Destination.Early.Post.Tests
open Trials

def wrong : Record := ⟨paid 100,1,⟨40,4⟩,⟨40,5⟩,7,100⟩
def said := {note 8 with heard:=.unknown,followed:=.unknown}
def audit (m : Message) (a := wrong) (ds : List Description := []) :=
  inspect (paid 100) pair m a true true ds

theorem conduct :
    audit said=some .yes ∧ audit {said with mode:=.oral}=some .yes ∧
    audit {said with mode:=.conduct}=some .yes ∧
    audit {said with mode:=.unexpressed}=none ∧
    audit {said with heard:=.no}=none ∧ audit {said with followed:=.yes}=none ∧
    audit said {wrong with against:=8}=some .no ∧
    audit said {wrong with byCreditor:=2}=none ∧
    audit said {wrong with credit:={paid 100 with id:=23}}=none ∧
    audit said {wrong with postedAt:=⟨40,3⟩}=none ∧
    audit said {wrong with heardAt:=⟨40,6⟩}=none ∧
    audit said {wrong with amount:=99}=none ∧
    audit said {wrong with against:=9}=none ∧
    audit ignored wrong []=some .no ∧
    audit ignored wrong [future]=some .yes ∧
    audit ignored wrong [{future with available:=⟨0,3⟩}]=some .no := by
  repeat' first | apply And.intro | rfl

def post (n : Nat) (f : File) (m : Message) (v := explanation) :=
  let p := paid n
  settle p (first {view:=v} p pair m usual [f])

theorem compare :
    post 110 known (note 8)=.recorded .appointed [⟨secondDebt,100⟩] 10 ∧
    post 1 known (note 8)=.recorded .appointed [⟨secondDebt,1⟩] 0 ∧
    post 100 (refuse known) ignored=.recorded .appointed [⟨secondDebt,100⟩] 0 ∧
    applied [refuse known] ignored strong=toA ∧
    applied [refuse missing] ignored=toA ∧
    post 200 known (note 8)=.pending .accounts 200 := by
  repeat' first | apply And.intro | rfl

end Dogma.Destination.Early.Post.Tests
