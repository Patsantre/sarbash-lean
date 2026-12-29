import Dogma.OfferTests
set_option autoImplicit false
namespace Dogma.Foreign.PersonalOffer.Tests
open Actor

def additional (k pos : Nat) :=
  {instruction true false with deal:=19,uid:=k,time:=⟨5,pos⟩}
def during (k pos : Nat) : Tender :=
  let f := (service true).frame
  {service true with frame:={f with directions:=f.directions ++ [additional k pos]}}
def atThree := {yes with time:=⟨5,3⟩}
theorem collision :
    atFive (during 12 2) [atThree] 1=some ⟨none,none,owing⟩ ∧
    atFive (during 12 2) [atThree] 2=some ⟨none,none,owing⟩ ∧
    atFive (during 12 2) [atThree] 3=none ∧
    atFive (during 8 2) [atThree] 2=none ∧
    atFive (during 6 2) [atThree] 2=none ∧
    atFive (during 13 2) [atThree] 3=some ⟨some .accept,some true,none⟩ ∧
    atFive (during 12 4) [atThree] 3=some ⟨some .accept,some true,none⟩ ∧
    atFive (during 12 4) [atThree] 4=none ∧
    (during 12 2).frame.assigned=true ∧
    opened (during 12 2).frame=opened (service true).frame ∧
    atFive {service true with frame:={(service true).frame with
      directions:=[additional 13 2,instruction true false]}} [atThree] 3=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Foreign.PersonalOffer.Tests
