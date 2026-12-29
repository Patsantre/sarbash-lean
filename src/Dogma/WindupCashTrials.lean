import Dogma.WindupBalance
import Dogma.JoinedPrecision
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Dogma.Windup.Tests.Cash
open Security
open Mortal.Tests (day small)

def limited (n cap : Nat) : Coverage :=
  {backing with book:={debtor with settled:=[paid n]}, bond:={backing.bond with cap:=cap}}
def action (n := 5) := {petition 1 with hi:=n}
def check (n : Nat) (cap := 5) (k := 5) := covered {} (limited n cap) [action k] cut cut



def firstCovered (z : Coverage) := face z - (atClose z.book).credited

theorem otherPriority (z : Coverage) :
    firstCovered z ≤ face z - absorbed z ∧
    (firstCovered z < face z - absorbed z ↔
     0<face z ∧ face z<z.book.obligation.units ∧
     0<(atClose z.book).credited ∧ (atClose z.book).credited<z.book.obligation.units) := by
  unfold firstCovered
  have m := size z
  unfold face at *
  omega

theorem boundaries :
    check 4=5 ∧ check 5=5 ∧ check 6=4 ∧ check 10=0 ∧ check 11=0 ∧
    check 4 15 10=6 ∧ check 5 5 3=3 ∧ check 6 5 3=2 ∧
    firstCovered (limited 5 5)=0 ∧
    covered {} (limited 5 5) [action 5,action 5] cut cut=5 ∧
    covered {} (limited 5 5) [{action 5 with target:=9}] cut cut=0 ∧
    covered {} (limited 5 5) [{action 5 with sent:=day 13}] cut cut=0 ∧
    covered {} (limited 6 5) [{action 5 with lo:=1,hi:=4}] cut cut=3 ∧
    covered {} {limited 5 5 with book:={debtor with settled:=[paid 3,small 2 2 (day 5) 2 3]}}
      [action 5] cut cut=5 := by
  repeat' first | apply And.intro | rfl
end Dogma.Windup.Tests.Cash

namespace Dogma.Joined.Events
open Windup.Security




theorem matched (f : Events) (h : f.Admissible) (p : Plan) (x : Coverage)
    (d : Personal.End.Demand) (c s : Moment)
    (ok : usable {} x d c s = true) (tim : f.InTime)
    (sec : Windup.Security.face x-absorbed x = f.cover p)
    (lo : d.lo=absorbed x) (hi : d.hi=d.lo+f.court.amount) :
    covered {} x [d] c s =
      covered {} (f.ledger p) [f.answerTo] f.closing.when f.observed := by
  rw [reindex _ _ _ _ _ _ ok lo hi,←(size x).2.1,sec,(f.sameSum h p).1]
  have good : f.presented p=true := (f.timely p).mpr tim
  simp [saved,good,Nat.min_comm]

end Dogma.Joined.Events
