import Dogma.CommissionBoundary
import Dogma.CommissionCauseTests
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 36000
namespace Dogma.ByLaw.Failure.Cause.Opening
open Failure.Example

def deal (i:=1) (pre:=false) : File :=
  {x with money:=[{cash 13 with time:=⟨1,i⟩}],
          deliveries:=[{supply 2 with time:=⟨1,i⟩}],beforeEntries:=pre}
def see (i pre) := inspectAt (deal i pre) now later
def other (i pre) := inspectAt {deal i pre with declared:=.pending,instruction:=no} now later

theorem first :
    see 0 false=afterBoth 100 10 ∧ see 0 true=afterBoth 100 10 ∧
    see 1 false=afterBoth 100 10 ∧ see 1 true=afterBoth 87 8 ∧
    see 2 false=afterBoth 87 8 ∧ see 2 true=afterBoth 87 8 ∧
    other 1 false=beforeBoth 100 10 ∧ other 1 true=beforeBoth 87 8 ∧
    other 2 false=beforeBoth 87 8 ∧ other 2 true=beforeBoth 87 8 := by
  repeat' first | apply And.intro | rfl

def histories (e : Evidence) := courses deal e [(old,later),(now,later)]
theorem consistent :
    histories .unknown =
      [(false,[beforeBoth 100 10,afterBoth 100 10]),(true,[beforeBoth 87 8,afterBoth 87 8])] ∧
    histories .conflict=[] ∧
    histories .yes=[(true,[beforeBoth 87 8,afterBoth 87 8])] ∧
    histories .no=[(false,[beforeBoth 100 10,afterBoth 100 10])] := by
  repeat' first | apply And.intro | rfl

def a := {cash 34 with id:=58,time:=⟨3,2⟩}
def b := supply 7
def settle (m : List Paid) (d : List Sent) :=
  inspectAt {x with money:=m,deliveries:=d} now later
theorem localNumbers :
    settle [a] [b]=afterBoth 66 3 ∧ settle [a,a] [b,b]=afterBoth 66 3 ∧
    settle [a,{cash 33 with id:=58}] [b]=none ∧
    settle [a] [b,supply 6]=none ∧
    settle [a,{a with right:=7}] [b,{b with right:=9}]=afterBoth 66 3 := by
  repeat' first | apply And.intro | rfl

end Dogma.ByLaw.Failure.Cause.Opening
