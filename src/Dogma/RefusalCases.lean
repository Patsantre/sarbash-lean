import Dogma.GroundsRelease
set_option autoImplicit false
namespace Dogma.Redress.Release.Trials
open Nature (Suit admits)
open Nature.Trials (claim reading)
open Redress.Cases (part)
def machine (done : Bool) : Suit :=
  {claim part with due:=⟨10,0⟩,completed:=if done then some ⟨14,0⟩ else none}
def refuse (own lost : Bool) : Refusal :=
  ⟨4,7,if own then 3 else 2,2,⟨17,0⟩,true,lost⟩
def refusalAnswer (cut own lost done : Nat) :=
  let q := machine (done==1)
  let t := Moment.mk cut 0
  let z := effective q t (refuse (own==1) (lost==1))
  [(!z).toNat,z.toNat,(!z && admits reading q t).toNat]

def proper := refuse true true
def prepay : Bond := ⟨77,4,6,.agreement,3,2,.doAct,.money 1,100⟩
def paid : Item Delivery := ⟨1,4,⟨7,0⟩,⟨77,3,2,.money 1,60⟩⟩
def offer : Substitute.Episode :=
  ⟨⟨21,7,2,3,⟨12,1⟩,true,.substitute,.money 1,30,false⟩,21,
    ⟨11,4,⟨12,2⟩,⟨7,2,3,.money 1,30⟩⟩,true,none⟩
def beforeOffer (done : Moment) :=
  ceased .either {machine false with completed:=some done} endDay none (some offer)
theorem stillDue :
    beforeOffer ⟨11,0⟩=false ∧ beforeOffer ⟨12,1⟩=false ∧
    beforeOffer ⟨12,2⟩=false ∧ beforeOffer ⟨12,3⟩=true ∧
    ceased .either {machine false with closed:=some ⟨12,1⟩} endDay none (some offer)=false ∧
    ceased .either {machine false with closed:=some ⟨12,3⟩} endDay none
      (some {offer with terms:={offer.terms with title:=true},entry:=some ⟨21,.money 1,3,⟨12,4⟩⟩})=false := by
  repeat' first | apply And.intro | rfl

def early := {machine false with completed:=some ⟨17,2⟩}
theorem changes :
    refusalAnswer 16 1 1 0=[1,0,1] ∧ refusalAnswer 17 1 1 0=[0,1,0] ∧
    refusalAnswer 17 1 1 1=[1,0,0] ∧ refusalAnswer 17 0 1 0=[1,0,1] ∧
    refusalAnswer 20 1 0 0=[1,0,1] ∧
    effective early endDay {proper with received:=⟨17,1⟩}=true ∧
    effective early endDay {proper with received:=⟨17,2⟩}=false ∧
    effective early endDay {proper with received:=⟨17,3⟩}=false ∧
    effective early endDay {proper with toWhom:=5}=false ∧
    effective early endDay {proper with delay:=false}=false ∧
    ceased .either (machine false) endDay (some proper) none=true ∧
    ceased .either (machine false) endDay none (some offer)=true ∧
    ceased .concurrent (machine false) endDay none (some offer)=false ∧
    ceased .either (machine false) endDay none (some {offer with reached:=false})=false ∧
    ceased .either (machine false) endDay none (some {offer with terms:={offer.terms with intent:=.ordinary}})=false ∧
    after (machine false) endDay (some proper) none .unknown false=.no ∧
    after (machine false) endDay none none .unknown false=.unknown ∧
    coverEnds .indication true false=false ∧ coverEnds .automatic true false=true ∧
    refundable (machine false) prepay endDay proper true [paid]=60 ∧
    refundable (machine false) prepay endDay proper false [paid]=0 ∧
    refundable (machine false) prepay endDay proper true [{paid with time:=⟨17,1⟩}]=0 := by
  repeat' first | apply And.intro | rfl


def otherCurrency (q u : Key) :=
  {offer with
    terms:={offer.terms with asset:=.money q}
    sending:={offer.sending with what:={offer.sending.what with object:=.money u}}}

theorem actualReason :
    let s := machine false
    let atDate := fun whenAt => reasonAt s endDay (some {proper with received:=whenAt}) (some offer)
    ceased .either s endDay none (some (otherCurrency 2 2))=true ∧
    after s endDay none (some (otherCurrency 2 2)) .no false=.no ∧
    ceased .either s endDay none (some (otherCurrency 2 1))=false ∧
    atDate ⟨17,0⟩=some (.fee,⟨12,2⟩) ∧ atDate ⟨12,1⟩=some (.refusal,⟨12,1⟩) ∧
    atDate ⟨12,2⟩=some (.simultaneous,⟨12,2⟩) ∧
    ceased .concurrent s endDay (some proper) (some offer)=false ∧
    ceased .concurrent s endDay (some {proper with received:=⟨12,2⟩}) (some offer)=true ∧
    reasonAt s endDay (some {proper with received:=⟨12,3⟩})
      (some {offer with terms:={offer.terms with title:=true},entry:=some ⟨21,.money 1,3,⟨12,4⟩⟩})=
        some (.refusal,⟨12,3⟩) ∧
    reasonAt s ⟨12,1⟩ (some proper) (some offer)=none := by
  repeat' first | apply And.intro | rfl

theorem replacement :
    let f := fun i r b m => replacementCheck i r b (machine false) endDay m
    f .indication true false .no=(true,.yes) ∧ f .indication false false .no=(false,.yes) ∧
    f .indication true false .yes=(true,.no) ∧ f .indication false false .yes=(false,.no) ∧
    f .indication true true .no=(true,.no) ∧ f .automatic true false .no=(true,.no) ∧
    f .indication true false .unknown=(true,.unknown) := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Release.Trials

namespace Dogma.Redress.Release.Court
open Exchange.Batch
def permitted (o : Order) (r : Exchange.Batch.Rule) (xs : Entries)
    (s : Nature.Suit) (t : Moment) (q : Evidence) :=
  s.obligation==o.lot && Nature.admits Nature.Trials.reading s t &&
  q==Evidence.no && (sue .accepted o r xs t {} (goodsClaim o o.lot.units) none)==some Answer.pass

theorem admitted (o r xs s t q) : permitted o r xs s t q=true ↔
    s.obligation=o.lot ∧ Nature.Eligible Nature.Trials.reading s t ∧
    q=.no ∧ sue .accepted o r xs t {} (goodsClaim o o.lot.units) none=some Answer.pass := by
  simp [permitted,Nature.admits_iff,Bool.and_eq_true,and_assoc]

open Exchange.Batch.Trials (sale cut record)
def ask (n : Nat) (rule : Exchange.Batch.Rule) (ended : Evidence) :=
  let o := sale 1 100
  permitted o rule (record 0 n) {Nature.Trials.claim o.lot with due:=o.due} cut ended

theorem cross :
    ask 0 {} .no=false ∧ ask 99 {} .no=false ∧ ask 100 {} .no=true ∧
    ask 0 {agreed:=some true} .no=true ∧ ask 0 {special:=some false,agreed:=some true} .no=false ∧
    ask 100 {} .yes=false ∧ ask 100 {} .unknown=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Release.Court
