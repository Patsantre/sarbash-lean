import Dogma.FormerAccrualTests
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.FormerAccrual.Tests

def demand (d p : Nat) := {ask 22001 with byDebtor:=d, bySurety:=p}



theorem partialReceipt :
    readout (rate .no) (demand 3600 0) = [(.retained,22000,22000,22000,22000)] ∧
    readout (rate .no) (demand 3599 1) = [(.retained,22000,21999,21999,21999)] ∧
    readout (rate .no) (demand 1800 1800) = [(.retained,22000,20200,20200,20200)] ∧
    readout (rate .yes) (demand 1800 1800) = [(.consent,22000,23800,22000,22000)] ∧
    readout (rate .no) (demand 3600 22000) = [(.retained,0,0,0,0)] ∧
    readout (rate .no) (demand 3601 22000) = [] := by
  repeat' first | apply And.intro | rfl

theorem onEleven :
    readout (onDay (mixed 2) 11) {ask 20000 with timing:=.daily,bySurety:=1} =
      [(.retained,26999,19999,19999,19999)] ∧
    readout (onDay (mixed 2) 11) {ask 20000 with timing:=.daily,byDebtor:=1} =
      [(.retained,26999,20000,20000,20000)] ∧
    readout (onDay (mixed 2) 11) {ask 20000 with byDebtor:=1} =
      [(.retained,26999,20000,0,0)] := by
  repeat' first | apply And.intro | rfl

end Dogma.FormerAccrual.Tests
