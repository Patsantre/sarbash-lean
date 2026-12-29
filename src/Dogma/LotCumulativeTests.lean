import Dogma.LotCumulative
import Dogma.LotBandTests
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 25000
namespace Dogma.Amount.PieceOrder.Repeat.Bands.Cumulative.Tests
open Components MixedPayment
open Repeat.Tests (history initial finalPay pair)
open Bands.Trial (paper a b alone rising falling invoice balance falseTerm)

def book (f : Data) (d:=paper) (e:=Evidence.yes) :=
  (Cumulative.read f d e).map Prod.snd
def capital : Parts := ⟨0,0,208,0⟩
def closed := Journal.closed ⟨200,300,83,0⟩
theorem threshold :
    book (alone 208)=some (.post 82 a (.closed ⟨0,300,492,0⟩)) ∧
    book falling=some (.post 81 b (.post 82 capital closed)) ∧
    invoice falling=some (.post 81 b (.post 82 a (.closed Bands.Trial.balance))) ∧
    book rising=invoice rising ∧
    book (pair 1 208)=some (.post 81 ⟨1,0,0,0⟩
      (.post 82 capital (.closed ⟨199,300,292,0⟩))) ∧
    book (pair 1 207)=some (.post 81 ⟨1,0,0,0⟩
      (.post 82 ⟨199,0,8,0⟩ (.closed ⟨0,300,492,0⟩))) ∧
    book (history [{initial 209 with uid:=91},{finalPay 208 with uid:=90}])=
      some (.post 91 b (.post 90 capital closed)) := by
  repeat' first | apply And.intro | rfl

theorem refusal :
    book falling {paper with what:={paper.what with terms:=falseTerm}}=none ∧
    book falling {paper with time:=⟨12,5⟩}=none ∧
    book (history [initial 209,{finalPay 208 with uid:=81}])=none ∧
    book (history [finalPay 208,initial 209])=none ∧
    book falling paper .unknown=none ∧ book falling paper .conflict=none ∧
    book falling paper .no=invoice falling paper .no := by
  repeat' first | apply And.intro | rfl
end Dogma.Amount.PieceOrder.Repeat.Bands.Cumulative.Tests
