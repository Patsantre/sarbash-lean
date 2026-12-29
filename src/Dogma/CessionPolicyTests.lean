import Dogma.CessionPolicy
set_option autoImplicit false
namespace Dogma.Cession.Policy.Tests
def original : Right := ⟨⟨7,17,12,.injury,2,3,.doAct,.money 1,80⟩,.ordinary,⟨⟨3,1⟩,none,none⟩⟩
def coverage : Bond := ⟨87,35,71,.agreement,6,3,.doAct,.money 1,90⟩
def f : Claim := ⟨12,⟨2,1⟩,3,2,6,12,coverage,original,.yes⟩
def a : Tranche := ⟨60,12,⟨51,35,⟨4,1⟩,⟨87,6,3,.money 1,30⟩⟩,⟨4,2⟩⟩
def b : Tranche := ⟨61,12,⟨52,35,⟨5,1⟩,⟨87,6,3,.money 1,60⟩⟩,⟨6,2⟩⟩
def amounts (c : Claim) (y := b) (t : Moment := ⟨6,2⟩) :=
  (two c a y t).map fun z =>
    (z.1.acquired.b.units,z.1.prior.b.units,z.2.acquired.b.units,z.2.prior.b.units,z.2.atDate)

theorem split :
    amounts f=some (30,50,50,0,⟨5,1⟩) ∧ amounts f b ⟨6,1⟩=none ∧
    (step f a ⟨4,1⟩ 80)=none ∧
    ((step f a ⟨4,2⟩ 80).map fun s => (s.acquired.b.creditor,s.prior.b.units))=some (6,50) ∧
    amounts f {b with receipt:={b.receipt with what:={b.receipt.what with units:=20}}}=
      some (30,50,20,30,⟨5,1⟩) ∧
    amounts f a=none ∧ amounts f {b with uid:=a.uid}=none ∧
    amounts f {b with receipt:={b.receipt with uid:=51}}=none ∧
    amounts f {b with receipt:={b.receipt with time:=a.receipt.time}}=none ∧
    amounts {f with duty:={coverage with units:=89}}=none := by
  repeat' first | apply And.intro | rfl

theorem who :
    coverage.direct a.receipt=true ∧ original.b.direct a.receipt=false ∧
    amounts {f with liable:=8}=none ∧ amounts {f with covered:=13}=none ∧
    amounts {f with right:={original with b:={original.b with source:=13}}}=none ∧
    amounts {f with applicable:=.unknown}=none ∧
    amounts f {b with event:=13}=none ∧
    amounts f {b with receipt:={b.receipt with deal:=17}}=none ∧
    amounts f {b with receipt:={b.receipt with what:={b.receipt.what with forKey:=7}}}=none ∧
    amounts f {b with receipt:={b.receipt with what:={b.receipt.what with giver:=4}}}=none ∧
    amounts f {b with receipt:={b.receipt with what:={b.receipt.what with recipient:=4}}}=none ∧
    amounts f {b with receipt:={b.receipt with what:={b.receipt.what with object:=.money 2}}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Policy.Tests
