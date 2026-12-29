import Dogma.GuaranteeReservedTests
import Dogma.Performance



set_option autoImplicit false
namespace Dogma.Guarantee.Revision.Reserved.Stage
open Trial (file ask cut)
structure Act where
  source : Key
  contract : Deal
  whenIssued : Moment
  judicial : Bool
  invalid : Bool

def orderOf (d : Bond) (t : Moment) (a : Act) :=
  a.source==d.source && a.contract==d.deal && a.judicial && a.invalid && a.whenIssued.through t

theorem order_iff (d t a) : orderOf d t a=true ↔
    a.source=d.source ∧ a.contract=d.deal ∧ a.judicial=true ∧ a.invalid=true ∧
    a.whenIssued.through t=true := by simp [orderOf,and_assoc]

def reduce : Rule := {scope:=.reduceFixed,condition:=some 71}
def cancel : Rule := {scope:=.revoke,condition:=some 72}
def docket := file [reduce,cancel]
def change (a : Edit) := ask docket a
def t : Moment := (change .cancel).arrived
def came (xs : List (Item Dogma.Delivery)) :=
  xs.filter (fun e => e.time.through t)
def against (xs : List (Item Dogma.Delivery)) (k : Nat) :=
  Trace.ordered (came xs) && ((came xs).all fun e =>
    e.uid != (change (.set k)).key && docket.origin.text.issued.earlier e.time) &&
  decide (volume builder t (came xs)+k=100 ∧ 0<k)
def lower (xs : List (Item Dogma.Delivery)) (k : Nat) :=
  check .writing docket (change (.set k)) 100 (if against xs k then [71] else []) [] cut
def revoke (acts : List Act) :=
  check .writing docket (change .cancel) 100 (if acts.any (orderOf builder t) then [72] else []) [] cut

theorem admissible (xs k) :
    against xs k=true ↔ Trace.Admissible (came xs) ∧
    (∀ e ∈ came xs, e.uid≠(change (.set k)).key ∧ docket.origin.text.issued.earlier e.time=true) ∧
    ∃ n, Received builder t (came xs) n ∧ n+k=100 ∧ 0<k := by
  simp [against,Trace.ordered_iff,List.all_eq_true,and_assoc,←received_iff]

theorem possible (xs k) : lower xs k=true ↔ against xs k=true ∧ k<100 := by
  have doc (n) : certified docket (change (.set n)) 100 cut=true := by rfl
  have day (n) : (change (.set n)).arrived.through cut=true := by rfl
  have rules : docket.rules=[reduce,cancel] := rfl
  have field (n) : (change (.set n)).change=.set n := rfl
  have form (n) : shape .writing (change (.set n)) reduce=true := by rfl
  rw [lower,check_iff,doc,day,rules]
  cases against xs k <;> simp [field,form] <;> simp [reduce,cancel,covers,and_comm]

theorem court (acts) : revoke acts=true ↔ ∃ a ∈ acts, orderOf builder t a=true := by
  rw [←List.any_eq_true]
  unfold revoke
  cases acts.any (orderOf builder t) <;> decide
end Dogma.Guarantee.Revision.Reserved.Stage
