import Dogma.GardenVisit
import Dogma.SupplyStory


set_option autoImplicit false
namespace Dogma.Replacement.Inner

theorem disagreement (f) (a : Coherent f) (b : Executed f)
    (c : f.gift≠none ∨ covered f=f.paid) :
    solution .quotation f=.entitled f.paid ∧ solution .explanation f=.noTransfer := by
  exact ⟨(primary ..).mpr ⟨a,b,.inl ⟨rfl,rfl⟩⟩,no_second f _ a b (by decide) c⟩

theorem equalDebts (f : Facts) (d : DebtCredit) (q : f.own=some d) (a : Coherent f) (b : Executed f)
    (u : d.amount=f.paid) (s : f.bond.units=f.paid) (k : d.against.units=f.paid) :
    internalBalance f=some (0,0) ∧ f.bond.answer.against≠f.person ∧
    d.against.debtor=f.person ∧ d.against.creditor=f.bond.debtor ∧
    solution .quotation f=.entitled f.paid ∧ solution .explanation f=.noTransfer := by
  have eq : covered f=f.paid := by
    have y := a.2.1
    simp [covered,q,u] at y ⊢
    omega
  have r := a.1 d q
  exact ⟨(inner_iff ..).mpr ⟨a,b,d,q,by omega,by omega⟩,Ne.symm b.1.1,
    r.2.1,r.2.2.1,disagreement f a b (.inr eq)⟩

structure GiftRecord where
  id : Key
  about : Bond
  payment : Item Delivery
  settled : Moment
  will : Generosity
  deriving Repr, DecidableEq

def fulfills (f : Facts) (x : GiftRecord) :=
  x.id != f.act.uid && x.about==f.bond && x.payment==f.act &&
    x.settled.through f.act.time && f.gift==some x.will &&
    consistent f && Foreign.taken f.t f.received && f.paid==f.bond.units

theorem completed (f x) : fulfills f x=true ↔
    x.id≠f.act.uid ∧ x.about=f.bond ∧ x.payment=f.act ∧ x.settled.through f.act.time=true ∧
    f.gift=some x.will ∧ Gift f x.will ∧ covered f=0 ∧
    Coherent f ∧ Executed f ∧ f.paid=f.bond.units := by
  have e : Foreign.taken f.t f.received=true ↔ Executed f := Foreign.receipt_iff ..
  simp only [fulfills,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,consistent_iff,e,and_assoc]
  constructor
  · rintro ⟨a,b,c,d,g,r,h,k⟩
    obtain ⟨w,n⟩ := r.2.2.1 _ g
    exact ⟨a,b,c,d,g,w,n,r,h,k⟩
  rintro ⟨a,b,c,d,g,_,_,r,h,k⟩
  exact ⟨a,b,c,d,g,r,h,k⟩

theorem release (f x) (h : fulfills f x=true) :
    f.bond.units-f.paid=0 ∧ solution .quotation f=.entitled f.paid ∧
    solution .explanation f=.noTransfer := by
  obtain ⟨_,_,_,_,g,_,_,a,b,z⟩ := (completed ..).mp h
  exact ⟨by omega,disagreement _ a b (.inl (by simp [g]))⟩

def document : GiftRecord := ⟨17,generous.bond,generous.act,⟨9,0⟩,⟨30,10,7,true,true⟩⟩
def changed (g : Generosity) :=
  fulfills {generous with gift:=some g} {document with will:=g}

theorem samples :
    fulfills generous document=true ∧ fulfills {generous with received:=false} document=false ∧
    fulfills generous {document with about:={generous.bond with source:=99}}=false ∧
    fulfills generous {document with payment:={generous.act with uid:=9}}=false ∧
    fulfills generous {document with settled:=⟨9,2⟩}=false ∧
    changed {document.will with assented:=false}=false ∧
    changed {document.will with intent:=false}=false ∧
    changed {document.will with performer:=31}=false ∧
    changed {document.will with beneficiary:=11}=false ∧
    internalBalance {commissioned with own:=some ⟨{Actor.buyer with units:=101},100,8⟩}=some (0,1) ∧
    internalBalance {commissioned with own:=some ⟨{Actor.buyer with deal:=99},100,8⟩}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Replacement.Inner
