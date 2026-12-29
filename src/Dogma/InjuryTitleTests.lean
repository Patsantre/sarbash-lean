import Dogma.InjuryTitleInsurance
set_option autoImplicit false
namespace Dogma.One.Injury.Title.Tests
open Dogma.Cession.Policy

def cut : Moment := ⟨6,2⟩
def event (k : Interest) : Item Event := ⟨12,17,⟨5,1⟩,⟨k.subject,20,10,true,true,true⟩⟩
def owner (k : Interest) : Site := ⟨k.subject,20,⟨5,1⟩⟩
def award (k : Interest) : Assessment :=
  ⟨12,17,⟨6,1⟩,10,20,k.subject,100,1,⟨⟨7,1⟩,none,none⟩⟩
def property := Interest.property 7
def health := Interest.bodily 7
def separate := Interest.personal 9 false

theorem rule (k : Interest) :
    arise (event k) (owner k) ⟨5,0⟩=none ∧
    arise (event k) (owner k) ⟨5,1⟩=some ⟨12,17,⟨5,1⟩,.injury,10,20,k.subject⟩ ∧
    value (event k) (owner k) cut none=none ∧
    value (event k) (owner k) ⟨5,1⟩ (some (award k))=none ∧
    value (event k) (owner k) cut (some (award k))=
      some ⟨12,17,12,.injury,10,20,.doAct,.money 1,100⟩ := by
  have A (t : Moment) (h : (event k).time.through t=true) : Delict (event k) (owner k) t :=
    ⟨h,rfl,rfl,rfl,show 10≠20 by decide,rfl,rfl,rfl⟩
  refine ⟨rfl,(arise_iff ..).mpr ⟨A _ rfl,rfl⟩,?_,?_,
    (value_iff ..).mpr ⟨A _ rfl,_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,show 0<100 by decide⟩,rfl⟩⟩
  · cases v : value (event k) (owner k) cut none with
    | none => rfl
    | some b => obtain ⟨_,_,h,_⟩ := (value_iff ..).mp v;cases h
  · cases v : value (event k) (owner k) ⟨5,1⟩ (some (award k)) with
    | none => rfl
    | some b =>
      obtain ⟨_,_,eq,⟨_,_,_,early,_⟩,_⟩ := (value_iff ..).mp v
      cases eq;cases early

def test (a : Event) (s := owner property) :=
  arise {event property with what:=a} s cut
def act := (event property).what
theorem boundaries :
    test act=some (content (event property)) ∧ test act (owner health)=none ∧
    test act {owner property with holder:=21}=none ∧
    test {act with actor:=20}=none ∧ test {act with affected:=19}=none ∧
    test {act with wrongful:=false}=none ∧ test {act with harm:=false}=none ∧
    test {act with caused:=false}=none ∧
    value (event health) (owner health) cut (some (award property))=none ∧
    value (event property) (owner property) cut (some {award property with incident:=11})=none ∧
    value (event health) (owner health) cut (some {award health with amount:=0})=none := by
  repeat' first | apply And.intro | rfl

def insurance : Bond := ⟨87,35,71,.agreement,6,20,.doAct,.money 1,110⟩
def repaired : Bond := ⟨12,17,12,.injury,10,20,.doAct,.money 1,100⟩
def paid : Tranche := ⟨60,12,⟨51,35,⟨5,3⟩,⟨87,6,20,.money 1,40⟩⟩,⟨6,2⟩⟩
def source (k : Interest) : Dossier :=
  ⟨event k,owner k,k,award k,insurance,12,.yes,⟨12,⟨5,1⟩,repaired,insurance,.yes⟩,[paid]⟩
def decided (k : Interest) := review (source k) cut
def transfers : Decision → Option (List (List (Option (Person × Nat × Nat × Moment))))
  | .examined _ .ready cases => some (cases.map fun p => p.entries.map fun y =>
      y.transfer.map fun z => (z.acquired.b.creditor,z.acquired.b.units,z.prior.b.units,z.atDate))
  | _ => none

theorem commonHistory :
    (decided property).payouts=[paid.receipt] ∧
    (decided health).payouts=(decided property).payouts ∧
    (decided health).obligation=some (content (event health)) ∧
    (decided health).decision=.retained repaired ∧
    transfers (decided property).decision=some [[some (6,40,60,⟨5,3⟩)]] ∧
    transfers (decided separate).decision=some [[some (6,40,60,⟨5,3⟩)]] ∧
    (decided (.personal 9 true)).decision=.retained repaired ∧
    (review {source health with interest:=property} cut).decision=.wrongSubject ∧
    (review {source property with risk:=13} cut).decision=.examined repaired .invalid [] ∧
    (review (source property) ⟨6,1⟩).decision=.examined repaired .pending [] := by
  repeat' first | apply And.intro | rfl

end Dogma.One.Injury.Title.Tests
