import Dogma.AssumedPledge
set_option autoImplicit false
namespace Dogma.Assumption.Protection
open Obligations.DebtAssumption



structure Grounds where
  byAsset : Option Bool
  byPact : Option Bool
  deriving Repr, DecidableEq

def aggregate (g : Grounds) : Option Bool :=
  if g.byAsset=some true ∨ g.byPact=some true then some true
  else if g.byAsset=some false ∧ g.byPact=some false then some false else none

theorem coverage (g : Grounds) :
    (aggregate g=some true ↔ g.byAsset=some true ∨ g.byPact=some true) ∧
    (aggregate g=some false ↔ g.byAsset=some false ∧ g.byPact=some false) ∧
    (aggregate g=none ↔ g.byAsset≠some true ∧ g.byPact≠some true ∧
      (g.byAsset=none ∨ g.byPact=none)) := by
  cases g with
  | mk a b => cases a with
    | none => cases b with
      | none => decide
      | some y => cases y <;> decide
    | some x => cases b with
      | none => cases x <;> decide
      | some y => cases x <;> cases y <;> decide

def pactGround (v : PledgeView) (r : Reason) : Option Bool :=
  if v=.quotation then some false else
    match r with
    | .agreement => some true
    | .ceased => some false
    | _ => none

theorem pactGround_iff (v r) :
    pactGround v r=some true ↔ v=.additionalPact ∧ r=.agreement := by
  cases v <;> cases r <;> decide

def grounds (v : PledgeView) (w : When) (c : SecurityFile Key Person) (asset : Key)
    (release cut seen : Defence.Time) :=
  if fits w c asset release cut seen then
    some (Grounds.mk (moved w c.ref asset release cut seen c.moves)
      (pactGround v (pact c release seen)))
  else none

def maintained (v w c asset release cut seen) :=
  (grounds v w c asset release cut seen).bind aggregate

theorem maintained_iff (v w c asset release cut seen) :
    maintained v w c asset release cut seen=some true ↔
      fits w c asset release cut seen=true ∧
      (moved w c.ref asset release cut seen c.moves=some true ∨
        v=.additionalPact ∧ ∃ p ∈ c.permissions, naming c release p=true ∧ seen.before p.known=false) := by
  cases ok : fits w c asset release cut seen <;>
    simp [maintained,grounds,ok,fun g => (coverage g).1,pactGround_iff,pact_iff]

theorem preserves (v w c asset release cut seen)
    (old : released v w c asset release cut seen=.property ∨
      released v w c asset release cut seen=.agreement) :
    maintained v w c asset release cut seen=some true := by
  rw [maintained_iff]
  rw [releasedByTransfer,releasedByPact] at old
  rcases old with ⟨a,b⟩ | ⟨a,_,b⟩
  · exact ⟨a,.inl b⟩
  · exact ⟨a,.inr b⟩

namespace Tests
def pending := {movement 11 2 with known:=⟨6,0⟩}
def evidence (k : Nat) (l : Nat) :=
  {asOwner 7 (l≠0) 1 (if l=2 then 6 else 1) with
    validFrom:=⟨1,0⟩,moves:=if k=0 then [] else [if k=2 then pending else movement 11 2]}
def both (k l : Nat) (v := PledgeView.additionalPact) :=
  maintained v .atRelease (evidence k l) 11 ⟨2,0⟩ ⟨4,0⟩ ⟨5,0⟩

theorem allPairs :
    both 0 0=some false ∧ both 0 1=some true ∧ both 0 2=none ∧
    both 1 0=some true ∧ both 1 1=some true ∧ both 1 2=some true ∧
    both 2 0=none ∧ both 2 1=some true ∧ both 2 2=none ∧
    result .additionalPact (evidence 2 1)=.unknown ∧ both 2 1 .quotation=none ∧
    both 0 1 .quotation=some false ∧
    grounds .additionalPact .atRelease (evidence 1 1) 11 ⟨2,0⟩ ⟨4,0⟩ ⟨5,0⟩=
      some ⟨some true,some true⟩ ∧
    grounds .additionalPact .atRelease (encumbered 0) 11 ⟨2,0⟩ ⟨4,0⟩ ⟨5,0⟩=none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Assumption.Protection
