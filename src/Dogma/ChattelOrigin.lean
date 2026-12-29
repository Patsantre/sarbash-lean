import Dogma.ChattelPriceTests
set_option autoImplicit false
namespace Dogma.Redress.Chattel.Price



theorem notEarlier (m v f s h r es out) (ans : hear m v f s h r es=some out)
    (a : Moment) (possible : a.inside s.x.low s.x.high=true)
    (e : Item Delivery) (inLog : e ∈ es) (seen : e.time.through f.cut=true) :
    a.through e.time=true := by
  have fits : aligned f s es=true := by
    by_cases q : aligned f s es=true
    · exact q
    simp [hear,q] at ans
  obtain ⟨_,_,_,_,_,_,all⟩ := (aligned_iff ..).mp fits
  have u := all e inLog seen
  simp [Moment.inside,Moment.through_iff] at u possible ⊢
  omega

theorem cannotUse (m v f s h r es) (e : Item Delivery) (inLog : e ∈ es)
    (seen : e.time.through f.cut=true) (early : s.x.high.through e.time=false) :
    hear m v f s h r es=none := by
  have q : aligned f s es≠true := by
    intro z
    obtain ⟨_,_,_,_,_,_,all⟩ := (aligned_iff ..).mp z
    have u := all e inLog seen
    simp [early] at u
  simp [hear,q]

namespace Tests
open Chattel.Trials (req f a)
def first (d : Nat) := {pay 100 with time:=⟨d,0⟩}
def last (n : Nat) := {add with what:={add.what with units:=n}}
theorem early :
    ask [first 1]=none ∧ ask [{take with time:=⟨1,0⟩}]=none ∧
    ask [first 5]=none ∧ ask [first 6]=some (.grant .creation) ∧
    ask [{take with time:=⟨5,1⟩}]=none ∧ ask [{take with time:=⟨6,0⟩}]=some .delivered ∧
    hear .filing .direct {f with thing:=82} sale .debtor (req a) [take]=none ∧
    hear .filing .direct {f with debtor:=3} sale .debtor (req a) [take]=none ∧
    ask [pay 63,last 37]=some .blocked ∧ ask [pay 63,last 37] .judgment=some (.grant .creation) ∧
    ask [pay 63,{last 37 with time:=⟨9,2⟩}]=some (.grant .creation) ∧
    ask [pay 100,{take with time:=⟨10,1⟩}]=some (.grant .creation) := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Redress.Chattel.Price
