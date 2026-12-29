import Dogma.PledgeTenderReport
import Dogma.PledgeAssessTests
set_option autoImplicit false
set_option maxHeartbeats 12500000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File
namespace Defense
namespace Tender

namespace Check
open Trial
def caseAt (q cash : Nat) (time := Moment.mk 1 3) (who := 2) : Input :=
  let i := currentOffer who q
  {i with facts:={i.facts with changed:=time,old:={i.facts.old with netSaleProceeds:=cash}}}

inductive Status where
  | declined (why : Effect)
  | paid | noRequest | missing
  | quoted (amounts : List (Ruling × Ruling))
  deriving Repr, DecidableEq

def summary (z : Docket) : Option Effect × Status :=
  (z.nominal.bind (fun y => y.1.why), match z.net with
    | .paid => .paid
    | .whole e => .declined e
    | .noRequest => .noRequest
    | .needEvidence => .missing
    | .independent => .declined .declinedOwn
    | .quoted ys => .quoted (ys.map fun y => y.2)
    | .alternatives _ u v => .quoted [(u,v)])

def run (i : Input) (a := On.beforeOffer) (n := 0) (r := Route.death heirs) :=
  let xs : Payments := if n=0 then ⟨[],[]⟩ else ⟨[],[Ledger.Check.after n]⟩
  (byOffer .start Lost.law i r .atRefusal a xs).map summary

def off (n : Nat) : Ruling := ⟨n,true,0⟩
def on_ (n : Nat) : Ruling := ⟨n,false,n⟩
def two (p q : Ruling) (e := (none : Option Effect)) :=
  some (e, Status.quoted [(p,q)])
def all_ := some (some Effect.declinedAll,Status.declined .declinedAll)
def face := some Effect.declinedOwn

theorem amountVsTerm :
    run (caseAt 4 6)=two (off 4) (off 4) ∧
    run (caseAt 5 6)=two (on_ 4) (on_ 4) face ∧
    run (caseAt 10 6)=all_ ∧
    run (caseAt 5 10)=two (on_ 0) (on_ 0) face ∧
    run (caseAt 5 6 ⟨3,0⟩)=two (off 4) (off 4) face ∧
    run (caseAt 4 6 ⟨3,0⟩)=two (on_ 4) (on_ 4) ∧
    run (caseAt 4 6 ⟨1,3⟩ 4)=two (on_ 4) (on_ 4) ∧
    run (caseAt 4 6) .face=two (on_ 4) (on_ 4) ∧
    run (caseAt 5 6) .face=two (off 4) (off 4) face :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem noCrossing :
    run (caseAt 4 6) .beforeOffer 2=two (off 4) (on_ 2) ∧
    run (caseAt 2 6) .beforeOffer 2=two (on_ 4) (off 2) ∧
    run (caseAt 5 6) .beforeOffer 2=two (on_ 4) (on_ 2) face ∧
    run (caseAt 8 6 ⟨1,3⟩ 4) .beforeOffer 2=all_ ∧
    run (caseAt 4 6) .beforeOffer 2 (.company Company.Check.union)=two (off 4) (on_ 2) ∧
    run (caseAt 2 6) .beforeOffer 2 (.company Company.Check.union)=two (on_ 4) (off 2) ∧
    run (caseAt 1 6) .beforeOffer 10=some (none,.paid) ∧
    run (caseAt 4 6 ⟨2,0⟩) .beforeOffer 2=some (none,.missing) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem positions :
    run (caseAt 4 6 ⟨2,1⟩) .beforeOffer=two (on_ 4) (on_ 4) ∧
    run (caseAt 4 6 ⟨2,1⟩) .throughOffer=two (off 4) (off 4) ∧
    run (caseAt 4 6 ⟨2,1⟩) .beforeRefusal=two (off 4) (off 4) ∧
    run (caseAt 4 6 ⟨2,2⟩) .throughOffer=two (on_ 4) (on_ 4) ∧
    run (caseAt 4 6 ⟨2,2⟩) .beforeRefusal=two (on_ 4) (on_ 4) ∧
    run (caseAt 4 6 ⟨2,2⟩) .throughRefusal=two (off 4) (off 4) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Check
end Tender
end Defense
end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
