import Obligations.Basic






namespace Obligations

structure PerformanceEvent where
  day : Nat
  accepted : Bool




inductive PerformanceHistory where
  | pending
  | fulfilled (event : PerformanceEvent)

structure DatedDuty (Party Act : Type) where
  duty : Obligation Party Act
  dueDay : Nat
  history : PerformanceHistory

def DatedDuty.DueAndOutstanding {Party Act : Type} (d : DatedDuty Party Act) (asOf : Nat) : Prop :=
  d.dueDay ≤ asOf ∧ match d.history with
    | .pending => True
    | .fulfilled event => asOf < event.day



def PerformanceHistory.missedPeriods (history : PerformanceHistory) (start asOf : Nat) : Nat :=
  match history with
  | .pending => asOf - start
  | .fulfilled event => min asOf event.day - start

end Obligations
