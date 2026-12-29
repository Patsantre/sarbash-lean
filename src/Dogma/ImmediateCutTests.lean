import Dogma.ImmediateTests
import Dogma.ImmediateContinuity
set_option autoImplicit false
set_option maxHeartbeats 8800000
namespace Dogma.Repeat.Immediate
open Life Life.Ledger Mixed Revision Integrated
namespace Check
open Pilot Positions.Tests
def stamp (n : Nat) := Moment.mk 4 n
def showAt (i : Integrated.Request) (pos : Nat) (xs : List Message := []) (negative:=false) :=
  let out := combine i {request with noDemand:=negative} (given xs (stamp pos)) letter
  out.toOption.map fun z => (z.2.episode.act,z.2.state,z.2.dueToSurety)
def stop (i : Integrated.Request) (pos : Nat) (xs : List Message := []) (negative:=false) :=
  match combine i {request with noDemand:=negative} (given xs (stamp pos)) letter with
  | .error .notCurrent => true
  | _ => false

def asRead (i : Integrated.Request) (pos : Nat) :=
  (showAt i pos [] true).map fun z => (z.1,z.2.1.atFiling)
def remains (i : Integrated.Request) (pos : Nat) :=
  (showAt i pos).map fun z => z.2.1.dueToDebtor
def first := given [item 5 .yes] ⟨4,4⟩
def last := given [item 5 .yes] ⟨4,5⟩

theorem noFuture :
    stop (two 0) 4=true ∧ stop (two 0) 4 [] true=true ∧
    asRead {two 0 with documents:=[]} 4=some (.no,.noFilingEvidence) ∧
    (showAt (two 0) 5).map (fun z => (z.1,z.2.1.atFiling))=
      some (.yes,.accrued 2 1 2) ∧
    asRead (two 0) 5=some (.conflict,.accrued 2 1 2) ∧
    remains (two 2) 6=some (some 2) ∧
    stop (attempt 2 2) 6=true ∧
    remains (attempt 2 2) 7=some (some 0) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem positionsMatter :
    stop (two 2) 6 [item 6 .yes]=true ∧
    stop (two 2) 6 [item 5 .yes]=true ∧
    stop (two 2) 8 [item 7 .yes]=false ∧
    (showAt (two 2) 8 [item 7 .yes]).isSome=true ∧
    stop (attempt 2 2) 8 [item 7 .yes]=true ∧
    stop (two 2) 6 [item 7 .yes]=false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem badInterval :
    rate first=some (.performed,.missed) ∧ rate last=some (.performed,.performed) ∧
    consistent first last .delivery=false ∧ consistent first last .dispatch=true ∧
    consistent {first with delivered:=⟨.no,.yes⟩} last .delivery=true ∧
    rate {first with delivered:=⟨.no,.yes⟩}=some (.performed,.pending) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Check
end Dogma.Repeat.Immediate
