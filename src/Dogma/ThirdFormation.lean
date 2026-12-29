import Dogma.Chapter01
import Dogma.SpecificAuthority


set_option autoImplicit false
namespace Dogma.Third.Formation
open Origin (Consent Assembly Agreed)
open Origin.Specific (Proposal meeting meeting_iff)

structure Dossier where
  terms : Arrangement
  version : Nat
  votes : List Consent
  proposals : List Proposal
  deriving Repr, DecidableEq

def signers (d : Dossier) : Assembly :=
  ⟨d.terms.left,d.terms.right,[],d.version,d.votes⟩

def issued (d : Dossier) (b : Bond) :=
  b.deal == d.terms.key && b.object == d.terms.subject &&
    meeting (signers d) d.proposals none (.create b) == some (.established b)

theorem issued_iff (d : Dossier) (b : Bond) :
    issued d b = true ↔ b.deal = d.terms.key ∧ b.object = d.terms.subject ∧
      d.proposals.filter (fun z => z.version == d.version) = [⟨d.version,none,.create b⟩] ∧
      b.debtor ≠ b.creditor ∧ Agreed (signers d) ∧
      (b.debtor = d.terms.left ∨ b.debtor = d.terms.right) ∧
      (b.creditor = d.terms.left ∨ b.creditor = d.terms.right) ∧
      b.basis = .agreement ∧ 0 < b.units := by
  simp [issued,meeting_iff,Origin.Permitted,Origin.Formation,Origin.CanChange,
    Origin.Assembly.people,signers,and_assoc]

def validate (d : Dossier) (xs : List Bilateral.Link) :=
  xs.all (fun x => issued d x.duty)

theorem noForeignDebtor (d : Dossier) (gs : List (Item Grant)) (p q : Person)
    (h : towards d.terms gs p q = true) (xs : List Bilateral.Link) (ok : validate d xs = true)
    (k : Person) : Bilateral.existsLink d.terms.key p k .allDuties xs = false := by
  apply One.no_new_liability d.terms gs p q h xs _ k
  intro x m _
  exact ((issued_iff ..).mp (List.all_eq_true.mp ok x m)).2.2.2.2.2.1

def pay (who : Person) (deal : Deal) : Bond :=
  ⟨9,deal,4,.agreement,who,20,.doAct,.service 9,1⟩
def contract (p deal : Nat) (b : Bond) : Dossier :=
  ⟨{coverage with left := p, key := deal},1,[⟨p,1⟩,⟨20,1⟩],[⟨1,none,.create b⟩]⟩

theorem stranger :
    towards coverage [employee .agreement .right] 30 20 = true ∧
    Bilateral.existsLink 7 30 20 .allDuties [⟨pay 30 7,.main⟩] = true ∧
    validate (contract 10 7 (pay 30 7)) [⟨pay 30 7,.main⟩] = false ∧
    issued (contract 10 7 (pay 10 7)) (pay 10 7) = true ∧
    issued (contract 30 8 (pay 30 8)) (pay 30 8) = true ∧
    issued (contract 30 8 (pay 30 7)) (pay 30 7) = false ∧
    issued {contract 30 8 (pay 30 8) with votes := [⟨30,2⟩,⟨20,1⟩]} (pay 30 8) = false := by decide
end Dogma.Third.Formation
