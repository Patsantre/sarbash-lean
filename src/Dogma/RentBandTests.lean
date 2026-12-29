import Dogma.RentBandNotice
set_option autoImplicit false
namespace Dogma.Unilateral.RentReview.Band.Tests
open RentReview.Tests (sample earlier last base)

def order (n : Nat) (rate : Nat) (t : Moment := ⟨5,1⟩) : QuestionAt :=
  ⟨variation,⟨rentDebt,.agreement,.open⟩,
    ⟨⟨8,7,⟨5,1⟩,⟨10,20,.alter⟩⟩,rentDebt,n⟩,
    sample,earlier,{last with rate:=rate},0,true,t⟩
def answer (q : QuestionAt) (v := Reading.both) :=
  (consult q v).map fun r => (r.proposed.units,r.market,r.timeAndNotice)

theorem twoLimits :
    Checked.proposed 95 {last with rate:=190}=none ∧
    answer (order 95 190)=some (95,.fits,true) ∧
    answer (order 95 190) .riseOnly=some (95,.notRequired,true) ∧
    answer (order 94 190)=some (94,.exceeds,true) ∧
    answer (order 94 190) .riseOnly=some (94,.notRequired,true) ∧
    answer (order 95 205)=some (95,.exceeds,true) ∧
    answer (order 95 205) .riseOnly=some (95,.notRequired,true) ∧
    answer (order 95 191)=some (95,.exceeds,true) ∧
    answer (order 95 189)=some (95,.fits,true) ∧
    answer (order 115 230)=some (115,.fits,true) ∧
    answer (order 115 229)=some (115,.exceeds,true) ∧
    answer (order 115 229) .riseOnly=some (115,.exceeds,true) := by
  repeat' first | apply And.intro | rfl

def lower := order 95 190
theorem authority :
    answer (order 100 190)=none ∧ answer (order 0 190)=none ∧
    answer (order 95 0)=some (95,.noComparison,true) ∧
    answer {lower with earlier:={earlier with series:={base with currency:=4}}}=
      some (95,.noComparison,true) ∧
    answer {lower with later:={lower.later with period:=1}}=some (95,.noComparison,true) ∧
    answer {lower with law:={variation with lawsAndTerms:=[]}}=none ∧
    answer {lower with term:={lower.term with limit:=.band 96 120}}=none ∧
    answer {lower with letter:={lower.letter with previous:={rentDebt with deal:=9}}}=none := by
  repeat' first | apply And.intro | rfl

def early := {lower with law:={variation with prior:=true}}
def wrong : Item Notice := {lower.letter.notice with what:=Notice.mk 10 21 .alter}
theorem received :
    answer (order 95 190 ⟨5,0⟩)=some (95,.fits,false) ∧
    answer early=some (95,.fits,false) ∧
    answer {early with date:=⟨5,2⟩}=some (95,.fits,true) ∧
    answer {early with date:=⟨5,2⟩,lag:=1}=some (95,.fits,false) ∧
    answer {early with date:=⟨6,0⟩,lag:=1}=some (95,.fits,true) ∧
    answer {lower with letter:={lower.letter with notice:=wrong}}=some (95,.fits,false) ∧
    answer {lower with reasonable:=false}=some (95,.fits,false) := by
  repeat' first | apply And.intro | rfl

end Dogma.Unilateral.RentReview.Band.Tests
