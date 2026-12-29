import Dogma.RecoveryFiguresTests
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace Dogma.Redress.Release.Worth.Tests
open Sign.Tests (pos)
open Exchange.Batch (Entries)

def claim (c : Case) (xs : Entries) (a := Reading.both) (v := Direction.distinct) (n := 9) :=
  (review c xs (pos n) a v).map fun r =>
    (r.applied,r.left,r.results.map fun z => (z.covered,z.canAsk))

def c := art book
def dollars := [price,repay 106]
def part := dollars ++ [fine 1 7,fine 2 8]

theorem fork :
    claim c [price,repay 105] .economic=some (105,(3,1),[(false,true)]) ∧
    claim c dollars .economic=some (106,(3,0),[(true,false)]) ∧
    claim c dollars .both=some (106,(3,0),[(false,true)]) ∧
    claim c part .both .distinct 7=some (106,(2,0),[(false,true)]) ∧
    claim c part .both .distinct 8=some (106,(0,0),[(true,false)]) ∧
    claim c part .paymentOfEach=some (106,(0,0),[(true,false)]) ∧
    claim (art {book with penalty:=0}) dollars .both=some (106,(0,0),[(true,false)]) ∧
    claim (art {book with penalty:=0}) dollars .paymentOfEach=some (106,(0,0),[(false,true)]) ∧
    claim (art bought) packet .economic=some (111,(3,0),[(true,false)]) ∧
    claim (art bought) packet .both=some (111,(3,0),[(false,true)]) := by
  repeat' first | apply And.intro | rfl

def transferred := [price,repay 105,fine 4 7]
theorem purpose :
    claim c transferred .both=some (105,(0,1),[(false,true)]) ∧
    claim c transferred .both .joined=some (106,(0,0),[(true,false)]) ∧
    claim c transferred .economic=some (105,(0,1),[(false,true)]) ∧
    claim c transferred .economic .joined=some (106,(0,0),[(true,false)]) ∧
    claim (art {book with complete:=.unknown}) dollars .economic=
      some (106,(3,0),[(false,true),(true,false)]) ∧
    claim (art {book with complete:=.unknown}) part .both=
      some (106,(0,0),[(false,true),(true,false)]) ∧
    claim (art {book with complete:=.conflict}) part=none ∧
    claim c [price,{repay 106 with deal:=98}] .economic=some (0,(3,106),[(false,true)]) ∧
    claim c [price,{repay 106 with time:=pos 10}] .economic=some (0,(3,106),[(false,true)]) ∧
    claim c [price,{repay 106 with time:=pos 5}] .economic=none := by
  repeat' first | apply And.intro | rfl

theorem independent :
    claim {c with possible:=false} dollars=some (106,(3,0),[(false,false)]) ∧
    claim {c with bars:=[.nature]} dollars=some (106,(3,0),[(false,false)]) ∧
    claim {c with exception:=.keepByLaw (pos 1)} part=some (106,(0,0),[(false,true)]) ∧
    claim {c with exception:=.keepByPact 7 ⟨1,2⟩} part=some (106,(0,0),[(false,true)]) ∧
    claim {c with exception:=.keepByPact 70 ⟨1,2⟩} part=none ∧
    claim {c with exception:=.keepByPact 7 ⟨1,0⟩} part=none ∧
    claim {c with exception:=.keepByLaw (pos 2)} part=none ∧
    claim {c with exception:=.keepByPact 7 ⟨1,2⟩,bars:=[.law]} part=
      some (106,(0,0),[(false,false)]) ∧
    claim c [{price with what:={price.what with units:=99}},repay 106]=none ∧
    claim c [price,Exchange.sent book.o.lot 1 34 (pos 2),repay 106]=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Release.Worth.Tests
