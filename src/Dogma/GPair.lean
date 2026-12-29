import IntegratedCases
import FixPlanTests
import Dogma.Consequences
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
namespace Dogma.Plural.ShareBack.Public
open Life Life.Ledger Revision Integrated Mixed
open Revision.PlanCheck.Tests

def one (n : Nat) (g : E.Shares) (path : Path) :=
  Integrated.Tests.recorded
    (input n [ev 2 (.agreed .creditorAndIncoming false false),pay 3 3 n]
      [] (doc (some path) {PlanCheck.Tests.ready with shares:=g})) [⟨3,.credited,path⟩]

def read (s : Request) (j : Nat) (q : Path) :=
  (Integrated.evaluate s).map fun z => (z.answer.principal.book.remaining,z.answer.review j q)

def twice (q : Path) (xs : List Event := []) (tags : List Model.Recourse := []) :=
  Integrated.Tests.recorded (input 2 ([ev 2 (.agreed .creditorAndIncoming false false),
    pay 3 3 1,pay 4 3 1] ++ xs) tags (doc (some q)
      {PlanCheck.Tests.ready with transfer:=.forD 1 false})) [⟨3,.credited,q⟩,⟨4,.credited,q⟩]

def back := Path.incomingRight 1 false
def returns (xs : List Event) (tags : List Model.Recourse) : Option (Except DerivedReturn.Error Nat) :=
  match Integrated.evaluate (twice back xs tags) with
  | .ok z => some (.ok z.answer.principal.book.remaining)
  | .error (.history why) => some (.error why)
  | .error (.checks _ _) => none

def test (s : Request) (j : Nat) (q : Path) := (read s j q).toOption

theorem current :
    test (one 4 .equal .equalPair) 3 .equalPair =
      some (0,.title ⟨3,.equalPair,3,2,2,0⟩ (.payable 2)) ∧
    test (one 3 .equal .equalPair) 3 .equalPair = some (0,.gap .indivisible) ∧
    test (one 3 (.own 1) (.agreedShare 1)) 3 (.agreedShare 1) =
      some (0,.title ⟨3,.agreedShare 1,3,2,2,0⟩ (.payable 2)) ∧
    test (twice .equalPair) 3 .equalPair = some (0,.gap .notSoleFull) ∧
    test (twice .equalPair) 4 .equalPair = some (0,.gap .notSoleFull) ∧
    returns [pay 5 2 2 3] [⟨5,3,back⟩,⟨5,4,back⟩] =
      some (.error (.primary (.original (.money (.unknown 5 "конкурирующие основания одной выплаты"))))) ∧
    returns [pay 5 2 2 3] [⟨5,3,back⟩] =
      some (.error (.primary (.original (.money (.recoveryOverrun 5 3 2 1))))) ∧
    returns [pay 5 2 1 3,pay 6 2 1 3] [⟨5,3,back⟩,⟨6,4,back⟩] = some (.ok 0) := by
  repeat' first | apply And.intro | rfl

theorem pair_iff (t : Life.Terms) (b : Life.Ledger.Book) (l : Line) (p w k : Nat)
    (expense : l.bearer = some p) (role : Life.Ledger.debtorRole t p = true)
    (link : attribution l = some (p,w)) (pos : 0 < l.credited) :
    entitlement t b l .equalPair = .ok (if p = t.original then t.incoming else t.original,k) ↔
      b.remaining = 0 ∧ b.credited = l.credited ∧ 2*k = l.credited := by
  simp [entitlement,link,expense,role,Nat.ne_of_gt pos,equalShares,Path.pool,
    pure,Except.pure,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  split
  · next h =>
      simp
      intro a b
      simp [a,b] at h
  · next h =>
      simp at h
      by_cases m : l.credited % 2 = 0
      · simp [h,m]
        exact (show ∀ (x y : Nat), x%2 = 0 → (x-x/2 = y ↔ 2*y=x) by intro x y e;omega) _ _ m
      · simp [h,m]
        exact (show ∀ (x y : Nat), ¬x%2 = 0 → ¬2*y=x by intro x y e;omega) _ _ m

theorem price_iff (t : Life.Terms) (b : Life.Ledger.Book) (l : Line) (p w k own : Nat)
    (expense : l.bearer = some p) (role : Life.Ledger.debtorRole t p = true)
    (link : attribution l = some (p,w)) (pos : 0 < l.credited) :
    entitlement t b l (.agreedShare own) = .ok (if p = t.original then t.incoming else t.original,k) ↔
      b.remaining = 0 ∧ b.credited = l.credited ∧ k+own = l.credited := by
  simp [entitlement,link,expense,role,Nat.ne_of_gt pos,Path.pool,
    pure,Except.pure,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  split
  · next h =>
      simp
      intro a b
      simp [a,b] at h
  · next h =>
      simp at h
      split
      · next bad =>
          simp [h]
          exact (show ∀ (x y z : Nat), x < z → ¬y+z=x by intro x y z e; omega) _ _ _ bad
      · next good =>
          simp [h]
          exact (Nat.sub_eq_iff_eq_add (Nat.le_of_not_lt good)).trans eq_comm

end Dogma.Plural.ShareBack.Public
