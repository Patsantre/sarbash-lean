import Dogma.ParticularConduct
import Dogma.GuaranteeInspection

set_option autoImplicit false
namespace Dogma.Faith.Particular
open Dogma.Guarantee



def documentedAbuse (g : Undertaking) (b : Bond) (p : Item Delivery) (c : Item Call) (t : Moment) :=
  abuse b p c t && g.id==c.deal && g.secured==c.what.debt &&
    g.parties.principal==c.what.principal && g.parties.named==c.what.beneficiary &&
    g.parties.guarantor==c.what.bank && g.issued.earlier c.time &&
    decide (c.time.day≤g.last) && moneyFor b.object g.object &&
    Settlement.resolve silent c.time.day g.quantity == some b.units

theorem documented_iff (g b p c t) : documentedAbuse g b p c t=true ↔
    abuse b p c t=true ∧ g.id=c.deal ∧ g.secured=c.what.debt ∧
    g.parties.principal=c.what.principal ∧ g.parties.named=c.what.beneficiary ∧
    g.parties.guarantor=c.what.bank ∧ g.issued.earlier c.time=true ∧
    c.time.day≤g.last ∧ (∃ k, b.object=Object.money k ∧
      g.object=Obligations.IndependentGuarantee.Subject.money k) ∧
    Settlement.Calculates silent c.time.day g.quantity b.units := by
  simp only [documentedAbuse,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    money_iff,Settlement.calculates,and_assoc]

def promised : Undertaking := ⟨8,⟨10,20,30⟩,3,.money 1,.fixed 4,⟨1,0⟩,14,6⟩
theorem addressed :
    let verdict := fun g c => documentedAbuse g Origin.b paid c ⟨3,2⟩
    verdict promised call=true ∧
    verdict promised {call with what:={call.what with bank:=40}}=false ∧
    verdict {promised with parties:={promised.parties with guarantor:=40}}
      {call with what:={call.what with bank:=40}}=true ∧
    verdict {promised with issued:=⟨3,2⟩} call=false ∧
    verdict {promised with last:=2} call=false ∧
    verdict {promised with secured:=4} call=false ∧
    verdict {promised with object:=.money 2} call=false ∧
    verdict {promised with quantity:=.fixed 5} call=false := by
  repeat' first | apply And.intro | rfl

end Dogma.Faith.Particular
