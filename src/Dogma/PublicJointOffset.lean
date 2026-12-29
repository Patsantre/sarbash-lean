import Dogma.OffsetReversion
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace Dogma.Plural.Against.Public
open Life Life.Ledger Revision Integrated Mixed
open Revision.PlanCheck.Tests

def paper (n face : Nat) : Notice.File :=
  {titles:=fun _ => some ⟨2,face,⟨1,0⟩⟩
   statements:=fun _ => some ⟨18,2,n,some ⟨1,0⟩,⟨1,0⟩,some true,some true,some true,some true,some true⟩
   ref:= fun _ => some 8, reading:=.whole}

def source (q : Path) (d : Notice.File) :=
  let i := input 4 [ev 2 (.agreed .creditorAndIncoming false false),ev 3 (.offsetApplied 2 4)]
    [] (doc (some q) PlanCheck.Tests.ready)
  Integrated.Tests.recorded {i with offsets:=d} [⟨3,.credited,q⟩]

def run (q : Path) (d : Notice.File) : Option (Except DerivedReturn.Error (Nat × Nat × Nat × E.Finding)) :=
  match Integrated.evaluate (source q d) with
  | .ok z =>
    let b := z.answer.principal.book
    some (.ok (b.cash,b.offset,b.remaining,z.answer.review 3 q))
  | .error (.history e) => some (.error e)
  | .error (.checks _ _) => none

theorem entry :
    run .equalPair (paper 4 4) = some (.ok (0,4,0,.title ⟨3,.equalPair,2,3,2,0⟩ (.payable 2))) ∧
    run .equalPair {} = some (.error (.primary (.offset (.missing 3 .reference)))) ∧
    run .equalPair (paper 4 0) = some (.error (.primary (.offset (.rejected 3 .titleLimit)))) ∧
    run (.agreedSubstitute 1) (paper 4 4) = some (.ok (0,4,0,.gap .outsideScope)) := by
  repeat' first | apply And.intro | rfl

end Dogma.Plural.Against.Public
