import Dogma.ForfeitFormsTests
set_option autoImplicit false
namespace Dogma.Forfeit.Law.Pressure.Record



def count (v : Reading) (s : Situation) (xs : List Talks) : Option Nat :=
  if Trace.ordered (xs.bind Talks.events) then some (attempts v s xs) else none

theorem measured (v s xs n) : count v s xs = some n ↔
    Trace.Admissible (xs.bind Talks.events) ∧
    (xs.filter (fun x => chain v s x.events)).length = n := by
  rw [←Trace.ordered_iff]
  cases a : Trace.ordered (xs.bind Talks.events) <;> simp [count,attempts,a]

theorem invalid (v s) (i m : Item Message) (r : Item Response) (f p)
    (e : i.uid = m.uid ∨ i.uid = r.uid ∨ m.uid = r.uid ∨
      i.time.earlier m.time = false ∨ m.time.earlier r.time = false) :
    series v s i m r f p = none := by
  cases k : series v s i m r f p with
  | none => rfl
  | some z =>
    obtain ⟨a,b,c,d,g⟩ := fresh _ _ _ _ _ _ _ _ k
    simp [a,b,c,d,g] at e

open Example
def meetings (n : Nat) (j := 4) :=
  [one [urge,reduceBy n],
   one [{urge with uid:=j,time:=⟨5,3⟩},{reduceBy n with uid:=5,time:=⟨5,4⟩}]]

theorem distinct :
    count .printed sample (meetings 39) = some 0 ∧
    count .printed sample (meetings 40) = some 2 ∧
    count .inferred sample (meetings 40) = some 0 ∧
    count .printed sample (meetings 40 1) = none ∧
    attempts .printed sample (meetings 40 1) = 2 ∧
    series .printed sample urge draft {reply with uid:=1} .signed .yes = none ∧
    series .printed sample urge draft {reply with time:=draft.time} .signed .yes = none ∧
    series .printed sample {urge with time:=draft.time} draft reply .signed .yes = none ∧
    (series .printed sample urge draft reply .signed .yes).isSome = true := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Law.Pressure.Record
