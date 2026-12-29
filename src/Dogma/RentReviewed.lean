import Dogma.RentReviewTests


set_option autoImplicit false
namespace Dogma.Unilateral.RentReview.Checked

def evaluate (q b p n s x y) := advise q b p n (compareAt s b n x y)

theorem reverse (r) : conclusion r=.yes ↔ r=.no := by
  cases r <;> decide

theorem positive (q b p n s x y z) (ok : evaluate q b p n s x y=some z) :
    z.1={b with units:=n} ∧ (z.2=.yes ↔
    s.original=b ∧ x.series=s.forSeries ∧ y.series=s.forSeries ∧
    b.object=.money s.forSeries.currency ∧ x.period=s.start ∧ y.period=s.finish ∧
    x.period<y.period ∧ 0<x.rate ∧ 0<y.rate ∧ n*x.rate≤b.units*y.rate) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := (review ..).mp ok
  exact ⟨rfl,(reverse _).trans (ratio ..)⟩

open Tests
def proposed (n : Nat) (q : Quote := last) :=
  (evaluate variation rentDebt ⟨rentDebt,.agreement,.open⟩ n sample earlier q).map
    fun z => (z.1.units,z.2)

theorem reuse :
    choice 111 (compareAt sample rentDebt 110 earlier last)=some (111,.yes) ∧
    proposed 110=some (110,.yes) ∧ proposed 111=some (111,.no) ∧
    proposed 111 {last with rate:=222}=some (111,.yes) ∧
    proposed 111 {last with period:=3}=some (111,.unknown) ∧
    proposed 100=none := by decide
end Dogma.Unilateral.RentReview.Checked
