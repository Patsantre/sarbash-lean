import Dogma.PaperListTests
import Dogma.PapersInventory


set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 20000
namespace Dogma.Personal.Papers.Listing.Order
open Tests Transfer EvidenceTest
theorem after (b z p e) (h : proper b z p e) : z.date.earlier e.time=true := h.2.2.2.2.2
def one : File := ⟨[first],.yes⟩
def record (t : Moment) :=
  (run [{Tests.a with time:=t}] .quotation b one,
   ask (credit 40) debt .underlying {send .underlying 40 with when:=t},
   Supplement.Trials.run (credit 40) Supplement.Trials.pledge
      {Supplement.Trials.letter 9 40 with when:=t})
theorem strict :
    record ⟨2,1⟩=(some (40,.remaining [first]),some (40,40),some (40,.due 40)) ∧
    record ⟨2,2⟩=(some (40,.remaining []),some (40,0),some (40,.due 0)) ∧
    run [] .quotation b ⟨[],.yes⟩=some (40,.openFacts) := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Papers.Listing.Order
