import Dogma.RentReview
set_option autoImplicit false
namespace Dogma.Unilateral.RentReview.Tests
def choice (n : Nat) (r : Evidence) (a := Faith.Authority.open) :=
  (advise variation rentDebt ⟨rentDebt,.agreement,a⟩ n r).map fun z => (z.1.units,z.2)
def base : Basis := ⟨81,3,1⟩
def sample : Sample := ⟨rentDebt,base,1,2⟩
def earlier : Quote := ⟨base,1,200⟩
def last : Quote := ⟨base,2,220⟩
def byRate (q : Quote) := choice 110 (compareAt sample rentDebt 110 earlier q)
theorem distinction :
    choice 110 .no=some (110,.yes) ∧ choice 110 .yes=some (110,.no) ∧
    choice 110 .conflict=some (110,.conflict) ∧ choice 110 .unknown=some (110,.unknown) ∧
    choice 110 .no (.band 90 105)=none ∧ choice 100 .no=none ∧
    choice 99 .no=none ∧ advise lease rentDebt ⟨rentDebt,.agreement,.open⟩ 110 .no=none ∧
    advise {variation with c:=household.c} rentDebt ⟨rentDebt,.agreement,.open⟩ 110 .no=none := by decide

theorem limits :
    byRate last=some (110,.yes) ∧ byRate {last with rate:=219}=some (110,.no) ∧
    byRate {last with period:=3}=some (110,.unknown) ∧
    byRate {last with series:={base with office:=82}}=some (110,.unknown) ∧
    byRate {last with series:={base with currency:=2}}=some (110,.unknown) ∧
    byRate {last with series:={base with method:=4}}=some (110,.unknown) ∧
    byRate {last with rate:=0}=some (110,.unknown) ∧
    compareAt sample {rentDebt with source:=7} 110 earlier last=.unknown := by decide
end Dogma.Unilateral.RentReview.Tests
