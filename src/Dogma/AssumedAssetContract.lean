import Dogma.AssumedAssetClause
import Dogma.AssumptionWills



set_option autoImplicit false
namespace Dogma.Assumption.Protection.Property
open Obligations.DebtAssumption (Signers Clause)
open Cession.Archive (clock)
abbrev Reference := Obligations.DebtAssumption.Ref Key Person
structure Provision where
  ref : Reference
  security : Key
  asset : Key
  kind : Term
  deriving DecidableEq

structure Case where
  rule : Provision
  base : Pact
  assents : Record
  asset : Facts
  agreed : Evidence

def moment (x : Case) : Moment := ⟨x.asset.cut.day,x.asset.cut.withinDay⟩
def parties (x : Case) :=
  match x.rule.kind with
  | .transfer => x.base.signers==Signers.debtors && x.base.clause==Clause.ordinary
  | .release | .promise => x.base.signers==Signers.creditorAndIncoming && x.base.clause==Clause.release

def Parties (x : Case) :=
  (x.rule.kind=.transfer ∧ x.base.signers=.debtors ∧ x.base.clause=.ordinary) ∨
  (x.rule.kind≠.transfer ∧ x.base.signers=.creditorAndIncoming ∧ x.base.clause=.release)

def baseline (x : Case) := x.base.decide x.assents x.asset.cut x.asset.seen
def prepared (x : Case) :=
  let b := x.asset
  let t := x.rule
  proper b && t.ref==b.deed.ref && t.ref==x.base.ref && t.asset==b.item && t.security==b.deed.id &&
    x.agreed==.yes && parties x && Wills.clear x.base x.assents.assents (moment x) &&
    (baseline x).toOption.any (fun d => d.finding==.transferred && d.mode==.replacement &&
      d.effective==some b.ready && !d.releaseDeclined)

def Admissible (x : Case) :=
  let b := x.asset
  let t := x.rule
  Good b ∧ t.ref=b.deed.ref ∧ t.ref=x.base.ref ∧ t.asset=b.item ∧ t.security=b.deed.id ∧
    x.agreed=.yes ∧ Parties x ∧ Wills.Ordinary x.base x.assents.assents (moment x) ∧
    ∃ d,baseline x=.ok d ∧ d.finding=.transferred ∧ d.mode=.replacement ∧
      d.effective=some b.ready ∧ d.releaseDeclined=false

theorem sameParties (x) : parties x=true ↔ Parties x := by
  cases h : x.rule.kind <;> simp [parties,Parties,h]

theorem aligned (x) : prepared x=true ↔ Admissible x := by
  cases g : baseline x <;> simp [prepared,Admissible,domain,sameParties,
    Wills.all_iff,g,Except.toOption,Option.any,and_assoc]

def examine (w : When) (x : Case) :=
  if prepared x then decideOn x.rule.kind w x.asset else none

theorem tested (w x p) : examine w x=some p ↔
    Admissible x ∧ decideOn x.rule.kind w x.asset=some p := by
  cases a : prepared x <;> simp [examine,a,←aligned]

theorem postponed (w) (x : Case) (t : Defence.Time) (g : x.rule.kind≠.promise) :
    (∃ p,examine w x=some p ∧ p.freedom=some t) ↔ Admissible x ∧ Freedom x.asset t := by
  constructor
  · rintro ⟨p,r,b⟩
    obtain ⟨h,j⟩ := (tested ..).mp r
    exact ⟨h,(conditional _ _ _ _ h.1 g).mp ⟨p,j,b⟩⟩
  rintro ⟨h,k⟩
  obtain ⟨p,r,b⟩ := (conditional _ w _ _ h.1 g).mpr k
  exact ⟨p,(tested ..).mpr ⟨h,r⟩,b⟩

theorem unconditional (w) (x : Case) (g : x.rule.kind=.promise) :
    (∃ p,examine w x=some p ∧ p.continues=some true) ↔
      Admissible x ∧ fits w x.asset.deed x.asset.item x.asset.ready x.asset.cut x.asset.seen=true ∧
       moved w x.asset.deed.ref x.asset.item x.asset.ready x.asset.cut x.asset.seen x.asset.deed.moves=some true := by
  rw [←promise]
  simp only [tested,g]
  constructor
  · rintro ⟨p,⟨h,r⟩,k⟩
    exact ⟨h,p,r,k⟩
  rintro ⟨h,p,r,k⟩
  exact ⟨p,⟨h,r⟩,k⟩
end Dogma.Assumption.Protection.Property
