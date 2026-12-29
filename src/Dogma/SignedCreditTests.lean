import Dogma.SignedCredit
set_option autoImplicit false
namespace Dogma.Plural.Formation.Register.Tests
open Defence.Personal

def terms : Base := ⟨8,23,1,153⟩
def votes := [(31,98),(32,98),(33,98),(81,98),(82,98)]
def signers : Credit := ⟨⟨31,[32,33]⟩,⟨81,[82]⟩,98,votes⟩
def no82 : Credit := ⟨⟨31,[32,33]⟩,⟨81,[]⟩,98,[(31,98),(32,98),(33,98),(81,98)]⟩
def current := edition terms signers
def book := [current]
def agreement := planned terms signers
def atCourt : Case :=
  ⟨agreement,81,50,⟨5,1⟩,⟨6,7⟩,
    [⟨1,23,⟨6,2⟩,⟨8,98,81,.parties [31,32],.elapsed false⟩⟩],
    [⟨2,23,⟨6,4⟩,⟨some 50,1,31,31,some ⟨6,6⟩⟩⟩]⟩

theorem identity :
    closed book terms signers=some agreement ∧
    closed book terms {signers with signatures:=votes.reverse}=some agreement ∧
    closed book {terms with amount:=154} signers=none ∧
    closed book {terms with deal:=24} signers=none ∧
    closed book {terms with currency:=2} signers=none ∧
    closed book {terms with number:=7} signers=none ∧
    closed book terms no82=none ∧ closed [current,current] terms signers=none ∧
    credit {terms with amount:=154} signers=some {agreement with face:=154} := by
  repeat' first | apply And.intro | rfl

theorem petition :
    hearing book terms signers atCourt 31=some .recorded ∧
    hearing book terms signers atCourt 32=some .openPlea ∧
    hearing book terms signers atCourt 33=some .ordinary ∧
    hearing book terms signers {atCourt with file:={agreement with face:=154}} 31=none ∧
    hearing book {terms with amount:=154} signers
      {atCourt with file:={agreement with face:=154}} 31=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Formation.Register.Tests
