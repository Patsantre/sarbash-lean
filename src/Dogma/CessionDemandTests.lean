import Dogma.CessionDemand
set_option autoImplicit false
namespace Dogma.Cession.Mail.Demand.Tests
open Cession.Trials Mail.Trials

def file (ls : List Letter) (ps : List Paper := []) (pos := 2)
    (es := [changeOf m]) (complete := true) :=
  inspectFile bare (inbox ls .writing ps) ⟨10,pos⟩ es complete

def ask := some (Report.mk m .mayAsk true)
def refused := some (Report.mk m .excluded false)
def known := some (Report.mk m .alreadyShown false)
def confirm : Paper := {contract with offered:=.confirmation,signer:=3}
def earlier := letter m 3 8 1
def later := letter m 3 9 2

theorem proofKinds :
    file [sentByNew]=ask ∧
    file [sentByNew] [contract] 1=ask ∧ file [sentByNew] [contract] 2=known ∧
    file [sentByNew] [{contract with offered:=.other}]=known ∧
    file [sentByNew] [confirm]=known ∧ file [sentByNew] [{confirm with signer:=6}]=ask ∧
    file [sentByNew] [{confirm with toParty:=7}]=ask ∧
    file [sentByNew] [{confirm with about:=u}]=ask ∧
    file [sentByNew] [{contract with establishes:=false}]=ask ∧
    file [earlier]=refused ∧ file [earlier,sentByNew]=refused ∧
    file [sentByNew,later]=refused ∧ file [sentByNew,later] [contract]=refused ∧
    file [sentByNew,{later with fromParty:=8}]=ask := by
  repeat' first | apply And.intro | rfl

theorem concerned :
    file []=none ∧ file [{sentByNew with addressed:=9}]=none ∧
    file [{sentByNew with names:=8}]=none ∧
    file [sentByNew] [] 2 [changeOf m] false=none ∧
    file [sentByNew] [] 2 [changeOf m,payAt 46 6 40 9 2]=ask ∧
    file [sentByNew] [] 2 [changeOf m,payAt 46 6 100 9 2]=none ∧
    file [sentByNew] [] 2 [changeOf m,payAt 46 3 100 9 2]=ask ∧
    file [sentByNew] [] 2 [changeOf m,changeOf u]=none ∧
    file [sentByNew,y] [] 2 [changeOf m,changeOf u]=some ⟨u,.excluded,false⟩ ∧
    file [earlier,letter u 7 9 2] [contract] 2 [changeOf m,changeOf u]=some ⟨u,.mayAsk,true⟩ ∧
    file [sentByNew] [] 2 [changeOf {m with debtor:=4}]=none := by
  repeat' first | apply And.intro | rfl
theorem conflict :
    file [sentByNew,{earlier with sent:=⟨9,2⟩}]=none ∧
    file [sentByNew,{earlier with sent:=⟨9,2⟩,about:=u}]=ask ∧
    file [sentByNew,{earlier with reached:=none}]=ask ∧
    file [sentByNew,earlier]=refused := by
  repeat' first | apply And.intro | rfl
def beforePay := letter m 3 5 2
def afterPay := letter m 3 5 4
def impossible := {beforePay with sent:=⟨5,4⟩}
def earlierPayment (l : Letter) (n : Nat) :=
  file [l,letter u 7 6 2] [] 2 [changeOf m,payAt 20 3 41 5 3,changeOf u n]
theorem twoTransfers :
    earlierPayment impossible 59=none ∧ earlierPayment impossible 100=none ∧
    earlierPayment beforePay 59=none ∧
    earlierPayment beforePay 100=some ⟨u,.mayAsk,true⟩ ∧
    earlierPayment afterPay 59=some ⟨u,.mayAsk,true⟩ ∧
    earlierPayment {impossible with about:={m with key:=55}} 59=some ⟨u,.mayAsk,true⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Mail.Demand.Tests
