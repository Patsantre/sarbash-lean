import Dogma.RelationBusiness

set_option autoImplicit false
namespace Dogma.Plural.JointDuty.Linkage


def byClause (f : File) (s : SideKind) (as : List Clause) (p : Person) :=
  limit .externalBasis f s {agreed:=binds f s as} none p

theorem conversion (f : File) (s : SideKind) (as : List Clause) (p : Person)
    (frame : Frame f) (many : (f.side s).plural=true)
    (person : p ∈ (f.side s).ids)
    (ok : ∃ x ∈ as, x.deal = f.deal ∧ f.key ∈ x.debts ∧ x.side=s ∧ x.accepted=true) :
    byClause f s as p = some f.face := by
  apply (limit_iff ..).mpr
  exact ⟨frame,person,Or.inl ⟨(determined_iff ..).mpr
    ⟨frame,(Parties.plural_iff ..).mp many,Or.inr (Or.inl ((binds_iff ..).mpr ok))⟩,rfl⟩⟩

def signed (a : Clause) :=
  (byClause brothers .payers [a] 10,byClause interest .payers [a] 10)

def mixed : Input := {debt:=money ⟨⟨10,[]⟩,⟨20,[21,22]⟩,.another⟩, actors:=[20,21],connection:=.yes}
def twoGroups : Input := {debt:=businessFile}
def trading : Input := {debt:=tractor,actors:=[20,21],connection:=.yes}

theorem sameTransaction :
    results twoGroups .citation = [(false,false),(true,true)] ∧
    results {twoGroups with connection:=.conflict} .citation = [] ∧
    results {twoGroups with claimException:=.yes} .citation = [(false,false),(true,false)] ∧
    results {twoGroups with byLaw:=[.holders],payException:=.yes} .citation =
      [(false,true),(false,true)] ∧
    results {twoGroups with undivided:=true,connection:=.no} .citation = [(true,true)] ∧
    results {twoGroups with contracts:=[offer true],connection:=.no} .citation = [(true,false)] ∧
    results {twoGroups with contracts:=[offer false],connection:=.no} .citation = [(false,false)] ∧
    signed (offer false) = (some 50,some 5) ∧
    signed (offer true) = (some 100,some 10) ∧
    signed {offer true with debts:=[7]} = (some 100,some 5) := by decide

theorem distinctions :
    results mixed .wholeSide = [(false,false)] ∧ results mixed .twoActors = [(false,true)] ∧
    results mixed .citation = [(false,true)] ∧
    results trading .wholeSide = [(false,true)] ∧ results trading .twoActors = [(false,true)] ∧
    results {trading with claimException:=.yes} .wholeSide = [(false,false)] ∧
    results {trading with actors:=[20,20]} .twoActors = [(false,false)] ∧
    assess tractor .holders .transaction [10] false = true ∧
    results {trading with connection:=.no,actors:=[]} .citation = [(false,false)] ∧
    results {trading with connection:=.unknown,actors:=[]} .citation =
      [(false,false),(false,true)] := by decide

end Dogma.Plural.JointDuty.Linkage
