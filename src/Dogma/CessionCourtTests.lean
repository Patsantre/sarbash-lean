import Dogma.CessionCourtTitle
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
namespace Dogma.Cession.Judgment.Tests
open Cession.Trials (m claim)
open Mail.Archive (ledger toRow)
def g : Pledge := ⟨70,(claim 100).b,6,⟨2,1⟩,none,true⟩
def o : Decree := ⟨m,70,(claim 80).b,6,true,true,true,some ⟨6,2⟩⟩
def f : Case := ⟨claim 80,g,o,.yes,true⟩
def atEnd (x : Case) (v := Scope.passage) (t := Moment.mk 6 2) := assess v x t
def done := Result.shifted (splitAt (claim 80) m 80)
def traditional (method asked : Bool) :=
  let old : Obligations.ClaimTransfer.Statutory.Case Key Person Object :=
    {ledger:=ledger 100 [] [toRow 40 3 20 4 1],
     basis:=.judicial (.pledgedRight method asked) (.decided true ⟨6,2⟩) .whole}
  ((old.atTime ⟨5,1⟩ ⟨6,2⟩).toOption).map fun z => (z.holder,z.remaining)

theorem archive (method requested : Bool) :
    traditional method requested =
      if (atEnd {f with cover:={g with method:=method},order:={o with petition:=requested}} .previous)==done
      then some (6,80) else some (3,80) := by
  cases method <;> cases requested <;> rfl

theorem alone :
    atEnd f=done ∧ atEnd {f with objects:=false}=done ∧
    atEnd f .passage ⟨5,0⟩=.blocked .early ∧
    atEnd f .passage ⟨6,1⟩=.undetermined ∧
    atEnd {f with statute:=.no}=.noTrigger ∧
    atEnd {f with statute:=.unknown}=.undetermined ∧
    atEnd {f with order:={o with effective:=false}}=.noTrigger ∧
    atEnd {f with cover:={g with method:=false}}=done ∧
    atEnd {f with cover:={g with method:=false}} .previous=.restricted ∧
    atEnd {f with order:={o with petition:=false}} .previous=.restricted := by
  repeat' first | apply And.intro | rfl

theorem theAsset :
    atEnd {f with r:=claim 80 .maintenance}=.blocked .personal ∧
    atEnd {f with order:={o with pledge:=71}}=.restricted ∧
    atEnd {f with order:={o with enforcement:=false}}=.restricted ∧
    atEnd {f with order:={o with winner:=5}}=.noTrigger ∧
    atEnd {f with cover:={g with asset:={g.asset with deal:=18}}}=.restricted ∧
    atEnd {f with cover:={g with holder:=5}}=.restricted ∧
    atEnd {f with cover:={g with throughDate:=some ⟨5,0⟩}}=.restricted ∧
    atEnd {f with cover:={g with asset:=(claim 79).b}}=.restricted := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Judgment.Tests
