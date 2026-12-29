import Dogma.PartRefusal
set_option autoImplicit false
namespace Dogma.Redress.Cooperate.Portion.Trial
open DefaultTime

def partialTerms : Instalments.Policy :=
  {separable:=true,together:=false,inconvenience:=true,provisions:=[⟨.terms,7,some 5,some 40⟩]}
def showUp (n : Nat) (day := 5) :=
  {offered with act:={offered.act with time:=⟨day,2⟩,what:={offered.act.what with units:=n}}}
def scheduled : Tender :=
  ⟨base.claim,base.places,[],showUp 40,true,⟨5,3⟩,base.cut,none,true,true,partialTerms⟩
def withoutClause : Tender := {scheduled with policy:={partialTerms with provisions:=[]}}
def demand : Receipt.Address := ⟨7,10,10,20,⟨5,2⟩⟩
def refusalOfPaper : Receipt.Denial := ⟨⟨7,10,20,10,⟨5,3⟩⟩,.issue⟩
def result (a : Tender) := (refusal a,mora a,
  hold a (some demand) none false (some refusalOfPaper) none Receipt.Trials.a)
def icon : Instalments.Case := {Instalments.setOfGoods false with separable:=false}
def underAct : Instalments.Policy :=
  {partialTerms with provisions:=[⟨.act,7,some 5,some 40⟩]}

theorem choices :
    result scheduled = (true,true,some 40) ∧
    result withoutClause = (false,false,none) ∧
    result {scheduled with policy:={partialTerms with together:=true}} = (false,false,none) ∧
    result {scheduled with offer:=showUp 41} = (false,false,none) ∧
    result {scheduled with offer:=showUp 40 4} = (false,false,none) ∧
    result {scheduled with offer:={scheduled.offer with place:=2}} = (false,false,none) ∧
    result {scheduled with correctTime:=false} = (false,false,none) ∧
    result {scheduled with ready:=false} = (false,false,none) ∧
    result {scheduled with policy:={partialTerms with provisions:=[⟨.terms,8,none,none⟩]}} =
      (false,false,none) ∧
    result {scheduled with policy:=underAct} = (true,true,some 40) ∧
    result {scheduled with policy:={underAct with sources:=.paragraph}} = (false,false,none) ∧
    result {withoutClause with policy:={withoutClause.policy with inconvenience:=false}} =
      (false,false,none) ∧
    result {withoutClause with policy:={withoutClause.policy with
        inconvenience:=false,threshold:=.strengthen}} = (true,true,some 40) := by
  repeat' first | apply And.intro | rfl

def prior (n : Nat) := {(showUp n 4).act with uid:=9}
def paid (n : Nat) := {withoutClause with paid:=[prior n]}
def checked (a : Tender) := certify a ⟨10,0⟩

theorem remainder :
    result (paid 60) = (true,true,some 40) ∧
    result (paid 61) = (false,false,none) ∧
    result (paid 59) = (false,false,none) ∧
    result {scheduled with paid:=[{prior 1 with uid:=10}]} = (false,false,none) ∧
    result {scheduled with paid:=[{prior 1 with time:=⟨5,2⟩}]} = (false,false,none) ∧
    (checked scheduled).map Delay.Span.part=some ⟨0,40⟩ ∧
    (checked (paid 60)).map Delay.Span.part=some ⟨60,100⟩ ∧
    (checked (paid 60)).map Delay.Span.debt=some base.claim ∧
    (checked scheduled).map (Delay.affects base.claim 39)=some true ∧
    (checked scheduled).map (Delay.affects base.claim 40)=some false ∧
    (checked (paid 60)).map (Delay.affects base.claim 59)=some false ∧
    (checked (paid 60)).map (Delay.affects base.claim 60)=some true := by
  repeat' first | apply And.intro | rfl

theorem painting :
    Instalments.decidePart .ordinary icon (Instalments.piece 50)=.losesFunction ∧
    (Instalments.actual icon ⟨Instalments.piece 50,1,true⟩ ⟨5,9⟩).openAmount=100 ∧
    (Instalments.actual {icon with separable:=true} ⟨Instalments.piece 50,1,true⟩
      ⟨5,9⟩).openAmount=50 := by decide
end Dogma.Redress.Cooperate.Portion.Trial
