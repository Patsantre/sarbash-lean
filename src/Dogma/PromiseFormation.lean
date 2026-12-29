import Dogma.PublicPrice

set_option autoImplicit false
namespace Dogma.Personal.Promise.FormationTest
open Obligations.Surety (Formation)

theorem invalid (f : Formation) :
    (form .citation f=.invalid ↔ f=.oralAgreement) ∧
    (form .author f=.void ↔ f=.oralAgreement) ∧
    (form .citation f=.noPact ↔ f=.notAgreed) ∧
    (form .citation f=.missingFact ↔ f=.byLaw false) := by
  cases f <;> first | decide | cases ‹Bool› <;> decide

theorem byReference (i : Instrument) (bs known a d) (f : File) (kind : Object) (born : Moment) :
    included i (.document d) bs known a {f with born:=born,debt:={f.debt with object:=kind}} =
    included i (.document d) bs known a f := by
  apply Bool.eq_iff_iff.mpr
  simp [linked]

theorem origin (o : PublicOrder) (b : Bond) (p : Person) (h : o.secures b=some p) :
    enough (some b.key) (some p) (some o.purchase.origin)=true ∧
    b=Sale.fee o.purchase ∧ p=o.authority ∧
    (∀ j, Founded (PublicPrice.cover o j).guaranty) := by
  obtain ⟨_,diff,_,_,_,_,z,e⟩ := (price ..).mp h
  refine ⟨rfl,z,e,fun j => ?_⟩
  simp [distinct,and_assoc] at diff
  exact ⟨diff.1,diff.2.1,diff.2.2,Or.inr rfl,Or.inl ⟨o.purchase.priceKey,rfl⟩⟩

def futureFile (kind : Object) : File :=
  {Window.workFile with born:=⟨3,1⟩,defaultAt:=some ⟨3,3⟩,debt:={Window.workFile.debt with object:=kind}}

def assessment (kind : Object) (d : Moment) (v := Window.lossCover) :=
  let f := futureFile kind
  recover v ⟨f,f.debt,1,40,.damages⟩ d

def result := Suit.mk 1 2 100 7 (.money 1) 40

theorem fixed (kind : Object) :
    assessment kind ⟨3,2⟩=none ∧ assessment kind ⟨3,3⟩=some result := by
  simp only [assessment,recover,prepare,beq_self_eq_true]
  exact ⟨rfl,rfl⟩

theorem differences :
    enough (some 7) none (some 71)=false ∧
    enough none (some 2) (some 71)=false ∧
    enough (some 7) (some 2) none=false ∧
    enough (some 7) (some 0) (some 71)=true ∧
    PublicOrder.secures {purchase with authority:=0} goodsPrice=none ∧
    assessment (.work 9) ⟨3,3⟩ {Window.lossCover with words:=.document 12}=none ∧
    assessment (.work 9) ⟨3,3⟩ {Window.lossCover with agreements:=[]}=none ∧
    assessment (.service 9) ⟨3,3⟩ {Window.lossCover with
      guaranty:={Window.lossCover.guaranty with formation:=.oralAgreement}}=none ∧
    assessment (.service 9) ⟨3,3⟩ {Window.lossCover with
      guaranty:={Window.lossCover.guaranty with formation:=.writtenOfferAccepted}}=some result := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Promise.FormationTest
