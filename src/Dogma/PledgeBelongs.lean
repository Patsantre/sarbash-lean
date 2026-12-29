import Dogma.PledgeDecisionTrials
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Personal.Transfer.Collateral.Damage.Denial

theorem matching (i v s e) (ok : Decision i v s=.ok e) :
    let f := i.file.payment
    f.i.check=.ok () ∧
    f.i.selects f.primary.b.key f.primary.b.debtor f.primary.b.creditor=true ∧
    f.active=true ∧ Inheritance.applies i.file i.data=true := by
  obtain ⟨_,⟨formed,d,c,scope,x,y⟩,_⟩ := (recognized ..).mp ok
  exact ⟨(founded ..).mpr formed,(selected ..).mpr ⟨d,c,scope⟩,x,y⟩

theorem cannotInvoke (i : Input) (v s)
    (wrong : let f := i.file.payment
      f.i.selects f.primary.b.key f.primary.b.debtor f.primary.b.creditor=false) :
    (∀ u, Decision i v s≠.ok u) ∧
    (∀ w l, readings w l (underlying i)=[]) := by
  constructor
  · intro u h
    exact Bool.noConfusion (wrong.symm.trans (matching _ _ _ _ h).2.1)
  intro w l
  apply Classical.byContradiction
  intro nonempty
  obtain ⟨_,d,c,k,_⟩ := coveredBy w l i nonempty
  exact Bool.noConfusion (wrong.symm.trans ((selected ..).mpr ⟨d,c,k⟩))

namespace Check
open Trial
def alter (n : Nat) (g : Instrument → Instrument) :=
  let i := requestAt n
  let f := i.file
  let p := f.payment
  {i with file:={f with payment:={p with i:=g p.i}}}
def onlyDebt (n : Nat) :=
  alter n (fun j => {j with scope:=.specified 8})
def verdict (i : Input) := Decision i .atRefusal .alsoLiability

theorem notThisSurety :
    read (onlyDebt 10) .atRefusal .alsoLiability ⟨2,1⟩=some .declinedAll ∧
    verdict (onlyDebt 10)=.error .otherDebt ∧
    verdict (onlyDebt 5)=.error .otherDebt ∧
    verdict (alter 10 (fun j => {j with creditor:=9}))=.error .otherDebt ∧
    verdict (alter 10 (fun j => {j with debtor:=9}))=.error .otherDebt ∧
    verdict (alter 10 (fun j => {j with formation:=.oralAgreement}))=.error .instrument ∧
    verdict (alter 10 (fun j => {j with surety:=1}))=.error .instrument ∧
    verdict {requestAt 10 with data:={all.data with words:=.document 15}}=.error .notCovered ∧
    verdict (requestAt 10)=.ok (some .declinedAll) ∧
    verdict (requestAt 5)=.ok (some .declinedOwn) := by
  repeat' first | apply And.intro | rfl
end Check
end Dogma.Personal.Transfer.Collateral.Damage.Denial
