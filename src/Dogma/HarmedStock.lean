import Dogma.Defects


set_option autoImplicit false
namespace Dogma.Defects.Stock
open Actor

structure Lot where
  number : Key
  owner : Person
  article : Key
  units : Nat
  counted : Moment
  deriving Repr, DecidableEq

structure Record where
  asset : Key
  delivery : Key
  mixed : Moment
  destroyed : Moment
  deriving Repr, DecidableEq

def matchesLot (c : Case) (x : Lot) (r : Record) (z : Damage) :=
  loss c z && z.asset == x.number && r.asset == x.number && r.delivery == z.event &&
    x.owner == z.victim && c.frame.principal.object == Object.thing x.article &&
    z.lost == x.units && x.counted.earlier r.mixed && c.frame.proposal.time.through r.mixed &&
    r.mixed.through r.destroyed && r.destroyed.through c.asOf

def Whole (c : Case) (x : Lot) (r : Record) (z : Damage) :=
  Bad c ∧ z.causedByMixing = true ∧ z.event = c.frame.proposal.uid ∧
  z.victim=c.frame.principal.creditor ∧ 0<z.lost ∧ z.asset=x.number ∧
  r.asset=x.number ∧ r.delivery=z.event ∧ x.owner=z.victim ∧
  c.frame.principal.object=.thing x.article ∧ z.lost=x.units ∧
  x.counted.earlier r.mixed=true ∧ c.frame.proposal.time.through r.mixed=true ∧
  r.mixed.through r.destroyed=true ∧ r.destroyed.through c.asOf=true

theorem stock_iff (c x r z) : matchesLot c x r z=true ↔ Whole c x r z := by
  simp [matchesLot,Whole,link_iff,and_assoc]

def independent (v : Reading) (c : Case) (x : Lot) (r : Record) (z : Damage) :=
  if matchesLot c x r z && c.frame.intact && c.frame.remote && !c.frame.assigned
  then quality v c else none

theorem who (v c x r z p) : independent v c x r z = some p ↔
    Whole c x r z ∧ c.frame.intact=true ∧ Outsider c.frame ∧
    ¬Commissioned c.frame ∧ p=c.frame.proposal.what.giver := by
  rw [← stock_iff,← remote_iff,← assigned_iff]
  unfold independent
  split
  · next ok =>
    simp only [Bool.and_eq_true,Bool.not_eq_true] at ok
    have bad := ((stock_iff ..).mp ok.1.1.1).1
    have hit := ok.1.1.1
    have ready := ok.1.1.2
    have other := ok.1.2
    have noOrder : c.frame.assigned=false := by simpa using ok.2
    simp [quality,target,(bad_iff _).mpr bad,hit,ready,other,noOrder]
    exact eq_comm
  next no =>
    simp [Bool.and_eq_true,and_assoc] at no
    simp
    intro a b d e
    have bad := no a b d
    simp [e] at bad

theorem notDebtor {v c x r z p} (hit : independent v c x r z=some p) :
    p≠c.frame.principal.debtor := by
  obtain ⟨_,_,out,_,rfl⟩ := (who ..).mp hit
  exact out.1

def lot : Lot := ⟨61,20,6,15,⟨5,1⟩⟩
def history : Record := ⟨61,8,⟨6,2⟩,⟨7,1⟩⟩
def harm : Damage := ⟨8,20,61,15,true⟩
def check (x:=lot) (r:=history) (z:=harm) := independent .context supply x r z
theorem trials :
    check = some 30 ∧ independent .literal supply lot history harm = some 30 ∧
    check {lot with number:=62} = none ∧ check {lot with owner:=10}=none ∧
    check {lot with article:=7}=none ∧ check {lot with units:=14}=none ∧
    check lot {history with delivery:=9}=none ∧
    check lot {history with mixed:=⟨6,0⟩}=none ∧
    check lot {history with destroyed:=⟨11,0⟩}=none ∧
    check lot history {harm with asset:=62}=none ∧
    check lot history {harm with causedByMixing:=false}=none ∧
    independent .context (incident (.thing 6) true false true 10 true) lot history harm=none ∧
    delay supply=some 10 := by decide
end Dogma.Defects.Stock
