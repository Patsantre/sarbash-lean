import Dogma.AssumedSurety
import Dogma.SuretyAmendment



set_option autoImplicit false
namespace Dogma.Personal.NewParty
open Assumption.Protection Life.Surety

inductive Membership where | fixed | moving deriving Repr, DecidableEq

structure Circle where
  atSigning : Option (List Person)
  atTransfer : Option (List Person)
  explicit : Bool
  security : Key
  transfer : Key
  giver : Person
  issued : Nat

def members (a : Membership) (c : Circle) :=
  match a with | .fixed => c.atSigning | .moving => c.atTransfer
def qualifies (a : Membership) (n : Notice) (eff : Nat) (c : Circle) :=
  c.explicit && c.security == n.security && c.transfer == n.transfer && c.giver == n.person &&
    decide (c.issued < eff) && (members a c).any fun xs => decide (n.incoming ∈ xs)

theorem circle_iff (a n eff c) :
    qualifies a n eff c = true ↔ c.explicit=true ∧ c.security=n.security ∧ c.transfer=n.transfer ∧
      c.giver=n.person ∧ c.issued < eff ∧ ∃ xs, members a c=some xs ∧ n.incoming ∈ xs := by
  cases h : members a c <;> simp [qualifies,h,Option.any,and_assoc]



def agreed (a : Membership) (b : Clock) (n : Notice) (eff : Nat) (cs : List Circle) (rs : List Reply) :=
  cs.any (qualifies a n eff) || consent b n rs
def positions (v : OldReading) (a : Membership) (b : Clock) (n : Notice) (eff : Nat)
    (cs : List Circle) (rs : List Reply) (oldStill : Bool) :=
  covers v oldStill (agreed a b n eff cs rs)

theorem incoming (v a b n eff cs rs oldStill) :
    (positions v a b n eff cs rs oldStill).2 = some true ↔
       (∃ c ∈ cs, qualifies a n eff c=true) ∨ (∃ r ∈ rs, Satisfies b n r) := by
  simp only [positions,covers,agreed,Option.some.injEq,Bool.or_eq_true,List.any_eq_true,consent_iff]
theorem previous (v a b n eff cs rs oldStill) :
    (positions v a b n eff cs rs oldStill).1 = some true ↔ oldStill=true ∧
      (v=.byPerson ∨ (∃ c ∈ cs, qualifies a n eff c=true) ∨ (∃ r ∈ rs, Satisfies b n r)) := by
  simp only [positions,old_iff,agreed,Bool.or_eq_true,List.any_eq_true,consent_iff]

def alert : Notice := ⟨2,3,4,3,1,8,5⟩
def group : Circle := ⟨some [2],some [2,3],true,2,3,4,0⟩
def respond (d : Nat) : Reply := ⟨2,3,4,true,some [3],d⟩
def recent (a : Clock) (when_ : Nat) := consent a {alert with delivered:=1} [respond when_]

theorem holding :
    qualifies .fixed alert 1 group=false ∧ qualifies .moving alert 1 group=true ∧
    qualifies .fixed alert 1 {group with atSigning:=some [3],atTransfer:=some []}=true ∧
    qualifies .moving alert 1 {group with atSigning:=some [3],atTransfer:=some []}=false ∧
    qualifies .moving alert 1 {group with atTransfer:=none}=false ∧
    qualifies .moving alert 1 {group with explicit:=false}=false ∧
    qualifies .moving alert 1 {group with issued:=1}=false ∧
    qualifies .moving alert 1 {group with giver:=5}=false ∧
    qualifies .moving alert 1 {group with transfer:=5}=false := by
  repeat' first | apply And.intro | rfl

theorem opposed :
    positions .byPerson .fixed .dispatch alert 1 [] [respond 9] true=(some true,some false) ∧
    positions .whole .fixed .dispatch alert 1 [] [respond 9] true=(some false,some false) ∧
    positions .byPerson .fixed .receipt alert 1 [] [respond 9] true=(some true,some true) ∧
    positions .byPerson .moving .dispatch alert 1 [group] [] false=(some false,some true) ∧
    positions .byPerson .fixed .dispatch alert 1 [group] [] false=(some false,some false) ∧
    recent .dispatch 6=true ∧ recent .dispatch 7=false ∧ recent .receipt 9=false ∧
    consent .receipt alert []=false ∧ consent .receipt alert [{respond 9 with person:=6}]=false := by
  repeat' first | apply And.intro | rfl

inductive Status where | gone | waiting | stays deriving Repr, DecidableEq
def code : Status → Nat | .gone => 0 | .stays => 1 | .waiting => 2
def amount (x : Status) := if x == .stays then 70 else 0


def current (person replied cut : Nat) (sent : Bool) :=
  if cut < 3 then (1,Status.stays)
  else if person == 2 && decide (replied ≤ cut) && (!sent || decide (replied ≤ 6)) then (2,.stays)
  else if sent && decide (6 < cut) then (2,.gone) else (2,.waiting)

theorem current_iff (person replied cut sent) :
    (current person replied cut sent).2 = .stays ↔
      cut < 3 ∨ (person=2 ∧ replied ≤ cut ∧ (sent=false ∨ replied ≤ 6)) := by
  unfold current
  cases sent <;> simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    Bool.not_eq_true']
  all_goals repeat' first | split | (simp_all; done) | (simp_all; omega)

def outcome (event : Nat) (personal : Bool) (prior cut : Nat) :=
  if cut < 3 then (1,Status.stays,70) else
  match event with
  | 1 => (2,if personal then .gone else .stays,if personal then 0 else 40-prior)
  | 2 => (2,.stays,70)
  | _ => (2,(current 2 7 cut true).2,70)

theorem succession (cut prior : Nat) (after : 3 ≤ cut) :
    outcome 1 false prior cut=(2,.stays,40-prior) ∧
    outcome 1 true prior cut=(2,.gone,0) ∧
    ∀ personal, outcome 2 personal prior cut=(2,.stays,70) := by
  simp [outcome,Nat.not_lt_of_ge after]

theorem order :
    current 2 6 6 true=(2,.stays) ∧ current 2 7 6 true=(2,.waiting) ∧
    current 2 7 7 true=(2,.gone) ∧ current 3 6 7 true=(2,.gone) ∧
    current 2 7 7 false=(2,.stays) ∧ current 3 6 7 false=(2,.waiting) ∧
    outcome 1 false 10 7=(2,.stays,30) ∧ outcome 3 false 10 6=(2,.waiting,70) := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.NewParty
