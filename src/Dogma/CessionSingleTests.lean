import Dogma.CessionSingle
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Cession.Prospect.Trials

def priorBill (key price day : Nat) :=
  {first with born:=⟨4,1⟩,right:={first.right with
    b:={first.right.b with key:=key,units:=price},
    terms:={first.right.terms with due:=⟨day,1⟩}}}
def existing (second : Sale) (description : Description) (v := Choice.one) :=
  let a := {now with agreed:=⟨5,1⟩}
  let xs := [priorBill 7 100 20,second]
  xs.filterMap fun x =>
    (snapshot a description xs x v ⟨5,2⟩ ⟨7,3⟩ true true).map fun z =>
      (z.part.acquired.b.key,z.part.acquired.b.units,z.acquired.date)

theorem invoice :
    existing (priorBill 8 20 20) bySale = [] ∧
    existing (priorBill 8 20 20) bySale .each = [(7,100,⟨5,1⟩),(8,20,⟨5,1⟩)] ∧
    existing (priorBill 8 20 20) {bySale with quantity:=some 100} = [(7,100,⟨5,1⟩)] ∧
    existing (priorBill 8 20 20) {bySale with due:=some ⟨20,1⟩} = [] ∧
    existing (priorBill 8 20 21) {bySale with due:=some ⟨20,1⟩} = [(7,100,⟨5,1⟩)] ∧
    existing (priorBill 8 20 20) bySale (confirmed 5 7) = [(7,100,⟨5,1⟩)] ∧
    existing (priorBill 8 20 20) bySale (confirmed 6 7) = [] ∧
    existing (priorBill 8 20 20) bySale (confirmed 5 8) = [] ∧
    existing (priorBill 7 20 20) bySale .each = [] := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Prospect.Trials
