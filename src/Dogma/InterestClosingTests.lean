import Dogma.InterestClosing
import Dogma.InterestLastDayTests
set_option autoImplicit false
set_option maxHeartbeats 11500000
set_option maxRecDepth 24000
namespace Dogma.Overdue.Period.Closing.Tests
open Period.Tests (hold x ordinary cutoff)
open Overdue.Trials (remittance)
def second := {remittance 5 3 14 1500 with uid:=18}
def finalPay := {remittance 5 4 17 5000 with uid:=19}
def late := {remittance 5 4 19 1 with uid:=20}
def all := [x,second,finalPay,late]
def atPos (k : Nat) (xs := all) :=
  {hold with book:={hold.book with payments:=xs},throughDay:=4,asOf:=⟨4,k⟩}
theorem beforeClose :
    ready (atPos 2)=true ∧ last (atPos 2).book ⟨4,17⟩ ∧
    volume hold.book.reason.debt ⟨4,2⟩ all=5000 ∧ ordinary (atPos 2) cutoff=some 150 ∧
    find (atPos 2)=none ∧ find (atPos 16)=none ∧ find (atPos 17)=some finalPay ∧
    find (atPos 19)=some finalPay ∧ ordinary (atPos 19) cutoff=some 150 := by
  unfold last
  repeat' first | apply And.intro | rfl | decide

def short := {finalPay with what:={finalPay.what with units:=4999}}
def xs := [x,second,short,late]
theorem newEvent :
    find (atPos 17 xs)=none ∧ find (atPos 19 xs)=some late ∧
    find (atPos 19 [x,second,{finalPay with what:={finalPay.what with recipient:=7}},late])=none ∧
    ready (atPos 2 [x,second,finalPay,{late with uid:=19}])=false ∧
    ready (atPos 2 [x,second,late,finalPay])=false ∧
    find (atPos 19 [x,second,{finalPay with time:=⟨4,0⟩}])=
      some {finalPay with time:=⟨4,0⟩} := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Period.Closing.Tests
