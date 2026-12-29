import Dogma.ChattelTrials



set_option autoImplicit false
namespace Dogma.Redress.Chattel

inductive Circle where | breached | existing
  deriving Repr, DecidableEq

def eligible (f : File) (c : Claim) :=
  c.debt.debtor == f.debtor && c.debt.debtor != c.debt.creditor && c.debt.units == 1 &&
    c.thing == f.thing && c.debt.object == Object.thing f.thing &&
    c.debt.conduct == Mode.doAct && Replacement.under398 (.give c.thing c.title c.individual false)

theorem broken_iff (f c) : live f c = true ↔ eligible f c = true ∧ c.defaulted = true := by
  simp only [live,eligible,Bool.and_eq_true]

def field (r : Circle) (f : File) (xs : List Claim) :=
  match r with
  | .breached => xs.filter (live f)
  | .existing => xs.filter (eligible f)

def calendar (r : Circle) (f : File) (x : Claim) :=
  if r == .existing && eligible f x && !x.defaulted then
    x.high.through x.due && x.filed.isNone
  else true

def contest (r : Circle) (m : Timeliness) (v : Control) (k : ProofState) (f : File)
    (xs : List Claim) (x : Claim) (h : Holding) (q : Request) : Option Why :=
  if xs.all (calendar r f) && regular f xs && (xs.filter (live f)).all (dateAllowed m f) &&
      q.suit.due == x.due && reachable v h && q.safeguarded && q.suit.obligation == x.debt &&
      q.terms == x.terms && Nature.accepts ⟨.permission,.lastResort⟩ q.suit f.cut .seizure &&
      decide (x ∈ xs) && live f x then byClaim k (field r f xs) x else none

theorem narrow (m v k f xs x h q) :
    contest .breached m v k f xs x h q = orderWith m v k f xs x h q := by
  have cal : xs.all (calendar .breached f) = true := by
    simp [List.all_eq_true,calendar]
  simp [contest,cal,field,orderWith]

theorem contest_iff (r m v k f xs x h q w) :
    contest r m v k f xs x h q = some w ↔
    (∀ y ∈ xs, calendar r f y = true) ∧
    Many.Distinct (xs.map (fun y => y.debt.key)) ∧ (∀ y ∈ xs, dates f y=true) ∧
    (∀ y ∈ xs, Right f y → dateAllowed m f y=true) ∧ q.suit.due=x.due ∧
    reachable v h=true ∧ q.safeguarded=true ∧ q.suit.obligation=x.debt ∧ q.terms=x.terms ∧
    Nature.accepts ⟨.permission,.lastResort⟩ q.suit f.cut .seizure=true ∧
    x ∈ xs ∧ Right f x ∧ Chosen k (field r f xs) x w := by
  have gate (b : Bool) (z : Option Why) : (if b then z else none)=some w ↔ b=true ∧ z=some w := by
    cases b <;> simp
  unfold contest
  rw [gate]
  simp [regular,Many.distinct_iff,List.all_eq_true,List.mem_filter,live_iff,byClaim_iff,and_assoc]

theorem immediate {r m v k f xs x h q w}
    (a : contest r m v k f xs x h q = some w) :
    x.defaulted = true ∧ x.due.through f.cut = true := by
  obtain ⟨_,_,_,times,_,_,_,_,_,_,here,liveNow,_⟩ := (contest_iff ..).mp a
  have due := ((dateAllowed_iff ..).mp (times x here liveNow)).1
  exact ⟨((broken_iff ..).mp ((live_iff ..).mpr liveNow)).2,(Bool.and_eq_true .. |>.mp due).2⟩

namespace Rivals
open Trials
def prior := {a with due := ⟨11,1⟩, filed := none, defaulted := false}
def decideFor (r : Circle) (xs : List Claim) (x : Claim) :=
  contest r .mature .direct .impossible f xs x .debtor (req x)

theorem twoReadings :
    decideFor .breached [prior,late] late = some .creation ∧
    decideFor .existing [prior,late] late = none ∧
    ranking .impossible (field .existing f [prior,late]) = some (prior,.creation) ∧
    decideFor .existing [prior,late] prior = none ∧
    decideFor .existing [{prior with thing := 999},late] late = some .creation ∧
    decideFor .existing [a,late] a = some .creation ∧
    decideFor .existing [a,b] b = some .suit ∧
    contest .existing .mature .direct .pending f [a,b] b .debtor (req b) = none ∧
    decideFor .existing [{a with filed := some ⟨8,0⟩},late] late = none ∧
    decideFor .existing [{prior with filed := some ⟨9,1⟩},late] late = none := by
  repeat' first | apply And.intro | rfl
end Rivals
end Dogma.Redress.Chattel
