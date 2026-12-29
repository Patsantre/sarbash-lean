import Dogma.ContinuationThingClaim
import Dogma.PledgeLedgerTests

set_option autoImplicit false
set_option maxHeartbeats 6800000
namespace Dogma.ContinuationThing.Tests
open Personal Personal.Promise
open Personal.Transfer.Collateral.Damage
open Current
open Obligations.Surety.Change (Succession)

def cut : Moment := ⟨2,2⟩
def death := Event.death Trial.heirs
def turn := Event.company Company.Check.conversion
def union := Event.company Company.Check.union
def singular : Obligations.Surety.Change.Transfer Person := ⟨4,1,.absent,none,none⟩
def noActs : Ledger.Payments := ⟨[],[]⟩


def withBond (b : Bond) : Input :=
  let i := Ledger.Check.fixed
  let f := i.file.payment
  {i with file := {i.file with payment := {f with primary := {f.primary with b := b}}},
          data := {i.data with words := .keys [7], catalogue := [b]}}

def article (n : Nat) : Bond :=
  {Ledger.Check.fixed.file.payment.primary.b with object := .thing 42, units := n}

def thing8 := withBond {Ledger.Check.fixed.file.payment.primary.b with object := .thing 42}

def original (e : Event) : History :=
  ⟨thing8,thing8.file.payment.primary.b,e,.lot,.ordinary,cut,noActs⟩

def one (e : Event) : History :=
  ⟨withBond (article 1),article 1,e,.individual,.ordinary,cut,noActs⟩

def pair (e : Event) (xs := noActs) : History :=
  ⟨withBond (article 2),article 2,e,.lot,.ordinary,cut,xs⟩

def early (q := 1) (p := 0) : Item Delivery :=
  ⟨89,11,⟨1,3⟩,⟨7,p,1,.thing 42,q⟩⟩
def late (q := 1) (p := 4) : Item Delivery :=
  ⟨91,11,⟨2,0⟩,⟨7,p,1,.thing 42,q⟩⟩

def summary (h : History) :=
  (review h).map fun z =>
    (z.original.debtor,z.current.debtor,z.original.object,z.upon,z.current.units,z.kind)

def material (h : History) (a : Natural.Terms := ⟨.yes,.yes⟩) : History :=
  let f := h.i.file.payment
  let g := {f.i with totalPaymentLimit := none,scope := .specified 7}
  {h with form := .material a,
          i := {h.i with file := {h.i.file with payment := {f with i := g}}}}

def withoutDefault (h : History) :=
  {h with i := {h.i with data := {h.i.data with defaultAt := none}}}

def atPrice : Valuation := ⟨some 99,none⟩
def proven (n : Nat) : Valuation := ⟨some 99,some n⟩
def money (q : Nat) := some (Natural.Amount.known (some ⟨1,2,100,7,.money 1,q⟩))
def goods (q : Nat) := some (Natural.Amount.known (some ⟨1,2,100,7,.thing 42,q⟩))



theorem B1286_noncash :
    Denial.linked thing8 = .ok () ∧
    allowed thing8 (heir Trial.heirs) cut = true ∧
    allowed thing8 (Company.atChange Company.Check.union 4) cut = true ∧
    inheritance thing8 Trial.heirs .atRefusal .whole cut = none ∧
    Company.examine thing8 Company.Check.union .atRefusal .whole cut = none ∧
    thing8.file.payment.primary.b = article 10 ∧
    thing8.file.payment.i.totalPaymentLimit = some 5 ∧
    review (original death) = some ⟨article 10,heir Trial.heirs,100,2,.ordinary,10,10⟩ ∧
    review (original union) =
      some ⟨article 10,Company.atChange Company.Check.union 4,100,2,.ordinary,10,10⟩ ∧
    review (original turn) =
      some ⟨article 10,Company.atChange Company.Check.conversion 0,100,2,.ordinary,10,10⟩ ∧
    review {original death with measure := .individual} = none ∧
    claim (original death) atPrice = some .unknown ∧
    claim (original death) (proven 9) = money 5 := by
  repeat' first | apply And.intro | rfl



theorem B1286_base :
    ((Succession.death 1 (recordedHeir Trial.heirs) true).atDay 0 0).debtor = 0 ∧
    ((Succession.death 1 (recordedHeir Trial.heirs) true).atDay 0 2).debtor = 4 ∧
    ((Succession.death 1 (recordedHeir Trial.heirs) false).atDay 0 2).standing = .ended ∧
    ((Succession.reorganization 1 0).atDay 0 2).standing = .continues ∧
    ((Succession.debtTransfer singular).atDay 0 2).standing = .awaitingConsent ∧
    review (one (.other singular)) = none ∧
    ((Succession.debtTransfer {singular with expressConsent := some (4,2)}).atDay 0 2).standing =
      .continues ∧
    review (one (.other {singular with expressConsent := some (4,2)})) = none := by
  repeat' first | apply And.intro | rfl

theorem individual42 :
    preserved (one death) = some ⟨article 1,heir Trial.heirs,100,2,.ordinary,1,1⟩ ∧
    preserved (one turn) =
      some ⟨article 1,Company.atChange Company.Check.conversion 0,100,2,.ordinary,1,1⟩ ∧
    preserved (one union) =
      some ⟨article 1,Company.atChange Company.Check.union 4,100,2,.ordinary,1,1⟩ ∧
    review {one death with xs := ⟨[early],[]⟩} = none ∧
    review {one death with xs := ⟨[],[late]⟩} =
      some ⟨article 1,heir Trial.heirs,100,2,.ordinary,1,0⟩ ∧
    preserved {one death with xs := ⟨[],[late]⟩} = none ∧
    review {one death with xs := ⟨[],[late 2]⟩} = none ∧
    review {pair death with measure := .individual} = none ∧
    review {pair turn with measure := .individual} = none := by
  repeat' first | apply And.intro | rfl

theorem issued :
    summary (pair death) = some (0,4,.thing 42,2,2,.ordinary) ∧
    summary (pair death ⟨[early],[]⟩) = some (0,4,.thing 42,1,1,.ordinary) ∧
    summary (pair death ⟨[],[late]⟩) = some (0,4,.thing 42,2,1,.ordinary) ∧
    summary (pair death ⟨[early],[late]⟩) = some (0,4,.thing 42,1,0,.ordinary) ∧
    summary (pair union ⟨[early],[]⟩) = some (0,4,.thing 42,1,1,.ordinary) ∧
    summary (pair turn ⟨[],[late 1 0]⟩) = some (0,0,.thing 42,2,1,.ordinary) ∧
    review (pair turn ⟨[],[late]⟩) = none ∧
    summary {original death with xs := ⟨[early 4],[late 5]⟩} =
      some (0,4,.thing 42,6,1,.ordinary) ∧
    summary {original union with xs := ⟨[early 4],[late 5]⟩} =
      some (0,4,.thing 42,6,1,.ordinary) := by
  repeat' first | apply And.intro | rfl

theorem ownDuty :
    claim (one death) atPrice = some .unknown ∧
    claim (one death) (proven 0) = some (.known none) ∧
    claim (one death) (proven 3) = money 3 ∧
    claim (one turn) (proven 9) = money 5 ∧
    claim (pair death ⟨[],[late]⟩) (proven 9) = money 5 ∧
    summary (withoutDefault (one death)) = some (0,4,.thing 42,1,1,.ordinary) ∧
    claim (withoutDefault (one death)) (proven 9) = some (.known none) ∧
    claim (material (one death)) atPrice = goods 1 ∧
    claim (material (pair turn)) (proven 9) = goods 2 ∧
    claim (material (pair death ⟨[],[late]⟩)) (proven 9) = goods 1 ∧
    claim (material (pair death ⟨[early],[late]⟩)) atPrice = none ∧
    review (material (one death) ⟨.no,.yes⟩) = none ∧
    review (material (one death) ⟨.yes,.unknown⟩) = none ∧
    review {(one death) with form := .material ⟨.yes,.yes⟩} = none := by
  repeat' first | apply And.intro | rfl


theorem falsification :
    review (pair death ⟨[early 1 4],[]⟩) = none ∧
    review (pair death ⟨[],[late 1 0]⟩) = none ∧
    review (pair death ⟨[{early with time := ⟨1,4⟩}],[]⟩) = none ∧
    review (pair death ⟨[],[{late with time := ⟨1,4⟩}]⟩) = none ∧
    review (pair death ⟨[],[{late with time := ⟨1,5⟩}]⟩) =
      some ⟨article 2,heir Trial.heirs,100,2,.ordinary,2,1⟩ ∧
    review (pair death ⟨[early],[{late with uid := 89}]⟩) = none ∧
    review (pair death ⟨[],[{late with what := {late.what with object := .thing 43}}]⟩) = none ∧
    review (pair death ⟨[],[{late with what := {late.what with forKey := 8}}]⟩) = none ∧
    review {one death with subject := {article 1 with source := 28}} = none ∧
    review {one death with subject := {article 1 with debtor := 4}} = none ∧
    review {one death with subject := {article 1 with object := .money 1}} = none ∧
    review {one death with i := recipient (one death).i (heir Trial.heirs)} = none := by
  repeat' first | apply And.intro | rfl

def personal :=
  {Trial.heirs with nature := {Trial.heirs.nature with debtor := ⟨true,false⟩}}
def wrong :=
  {Trial.heirs with death := {Trial.heirs.death with who := 9},
                    accepted := {Trial.heirs.accepted with deceased := 9}}

theorem grounds :
    allowed (one (.death wrong)).i (heir wrong) cut = true ∧
    review (one (.death wrong)) = none ∧
    review (one (.death personal)) = none ∧
    review (one (.death {Trial.heirs with accepted := {Trial.heirs.accepted with accepted := false}})) =
      none ∧
    review (one (.company {Company.Check.conversion with registration := .pending})) = none ∧
    review (one (.company {Company.Check.union with form := .division,allocation := .unresolved})) =
      none ∧
    review {one turn with cut := ⟨1,3⟩} = none ∧
    review {one death with cut := ⟨1,4⟩} = none ∧
    summary (one (.death {Trial.heirs with accepted := {Trial.heirs.accepted with value := 0}})) =
      some (0,4,.thing 42,1,1,.ordinary) := by
  repeat' first | apply And.intro | rfl




def wrongStart : History :=
  let b := {article 1 with debtor := 9}
  ⟨withBond b,b,.death wrong,.individual,.ordinary,cut,noActs⟩

def misleading : Frame :=
  ⟨wrongStart.deed,wrongStart.original,true,some 3,1,0⟩

theorem rewriting :
    eligible misleading = false ∧
    eligible (current misleading (heir wrong)) = true ∧
    demand .ordinary (current misleading (heir wrong)) = some ⟨1,2,100,7,.money 1,3⟩ ∧
    locate wrongStart = some (heir wrong) ∧
    review wrongStart = none ∧
    review {one death with i := {(one death).i with
      data := {(one death).i.data with catalogue := [{article 1 with source := 28}]}}} = none ∧
    review {one death with i := {(one death).i with
      data := {(one death).i.data with catalogue := [article 1,article 1]}}} = none := by
  repeat' first | apply And.intro | rfl

def special := material (pair death ⟨[],[late]⟩)
def usual := {special with form := .ordinary}

theorem sameNumber :
    summary special = some (0,4,.thing 42,2,1,.inKind) ∧
    summary usual = some (0,4,.thing 42,2,1,.ordinary) ∧
    claim special (proven 1) = goods 1 ∧ claim usual (proven 1) = money 1 ∧
    claim special atPrice = goods 1 ∧ claim usual atPrice = some .unknown ∧
    claim special (proven 19) = goods 1 ∧ claim usual (proven 19) = money 19 := by
  repeat' first | apply And.intro | rfl


theorem witness :
    Facts (one death) (heir Trial.heirs) ∧
    Authority (one death) (heir Trial.heirs) ∧
    ∃ z, preserved (one death) = some z ∧ z.party = heir Trial.heirs ∧ z.left = 1 := by
  have facts : Facts (one death) (heir Trial.heirs) := (check_iff ..).mp rfl
  have cause : Authority (one death) (heir Trial.heirs) := (locate_iff ..).mp rfl
  exact ⟨facts,cause,(extent_iff facts _).mpr ⟨cause,by decide,rfl⟩⟩


def cashInput : Input := withBond Ledger.Check.fixed.file.payment.primary.b
theorem cashControl :
    (Ledger.see cashInput (.death Trial.heirs) .atRefusal .whole cut noActs).bind
      Ledger.View.claim = some ⟨1,2,100,7,.money 1,5⟩ ∧
    review {original death with i := cashInput,subject := cashInput.file.payment.primary.b} = none := by
  exact ⟨rfl,rfl⟩

end Dogma.ContinuationThing.Tests
