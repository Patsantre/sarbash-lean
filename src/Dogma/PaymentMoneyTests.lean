import Dogma.PaymentBargainMoney
set_option autoImplicit false
set_option maxRecDepth 15000
namespace Dogma.Reserve.PaymentBargain.Money.Trial
def last : Moment := ⟨10,0⟩
def next : Moment := ⟨10,1⟩
def deal (a : Thing) : Pact := ⟨true,31,11,22,a,71,81,last⟩
def sent (a : Thing) : Wire := ⟨31,11,22,a,⟨1,1⟩,20⟩
def rub : Thing := .money 5
def a : Refunds.Case :=
  ⟨.automatic,.independent,
    ⟨deal rub,sent rub,⟨71,11,22,rub,6,.scheduledPayment 0⟩,⟨2,1⟩,true,⟨31,82,last⟩,none⟩,
    none,.none⟩
def foreignAsset := {a with file:={a.file with due:={a.file.due with asset:=.bonds 51,basis:=.delivery}}}
def twoSeries := {foreignAsset with file:={foreignAsset.file with pact:=deal (.bonds 52),funding:=sent (.bonds 52)}}
def receipt : Item Refunds.Receipt := ⟨91,31,next,⟨71,22,11,rub,6,true⟩⟩
def ask (x : Refunds.Case) : Income.Inquiry := ⟨x,5,.silent,2,false,false,false⟩
def blank : Negotiation := ⟨none,false,none,none,false⟩
def openUse := ask {a with redirect:=.unknown}
def changed := ask {a with redirect:=.agreed 72 ⟨72,11,22,rub,6,.payment⟩ last}
def fee (x : Income.Inquiry) := (report x [] next blank).bind (fun r => r.income.charge)
theorem wrongAsset :
    (assess (ask foreignAsset) [] next blank).bind (fun r => r.explanation)=some (.author,20) ∧
    (Refunds.decideOn twoSeries [] next).bind (ifWithheld twoSeries next)=some (.author,20) ∧
    report (ask foreignAsset) [] next blank=none ∧ reason (ask foreignAsset) [] next=none ∧
    reason (ask twoSeries) [] next=none ∧
    zero (ask foreignAsset) next=none ∧ zero (ask twoSeries) next=none ∧
    report {ask a with currency:=6} [] next blank=none ∧
    reason (ask {a with file:={a.file with due:={a.file.due with creditor:=23}}}) [] next=none := by
  repeat' first | apply And.intro | rfl

theorem competing :
    reason (ask a) [] next=some (.author,20) ∧
    reason (ask a) [receipt] next=some (.author,14) ∧
    reason changed [] next=some (.extension,14) ∧
    titleOnly openUse next=some .exceptDeposit ∧ zero openUse next=some 0 ∧ fee openUse=none ∧
    titleOnly {openUse with contract:=.excludeFee} next=some .excluded ∧
    zero {openUse with contract:=.excludeFee} next=some 0 ∧
    zero {openUse with contract:=.unknown} next=none ∧
    titleOnly {openUse with contract:=.includeFee} next=some .specialContract ∧
    zero {openUse with contract:=.includeFee} next=none ∧
    fee {ask a with contract:=.includeFee}=some 18 ∧ fee (ask a)=some 0 := by
  repeat' first | apply And.intro | rfl
end Dogma.Reserve.PaymentBargain.Money.Trial
