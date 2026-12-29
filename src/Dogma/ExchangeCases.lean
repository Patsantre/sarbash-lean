import Dogma.ExchangeTitle
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Cession.Exchange.Trials
open Cession.Trials

def f (o : Intention) (n := 10000) : File :=
  ⟨claim n,m,23,24,⟨3,6,true,true,n⟩,o,some o⟩
def sold := f (.sale 1 7000 ⟨7,1⟩)
def traded := f (.barter 1 7000 ⟨7,1⟩)
def gift := f .gift
def clear : Review := ⟨m,23,88,⟨5,1⟩,.no⟩
def defect := {clear with known:=⟨8,2⟩,failure:=.yes}
def payIn (n := 7000) (o := Object.money 1) : Item Delivery :=
  ⟨71,23,⟨9,1⟩,⟨24,6,3,o,n⟩⟩
def cs : Return.Cost := ⟨52,7,.foundational 88,9,10,6,1,0,m⟩
def viewAt (x : File) (d : Nat) (ps : Entries := []) (u := clear) (xs : List Return.Cost := [])
    (v := Return.Test.list) (s := d) :=
  decideFile x u v ⟨d,3⟩ ⟨s,3⟩ ps xs
def fate (x : File) (d : Nat) (ps : Entries := []) (u := clear) (xs : List Return.Cost := [])
    (v := Return.Test.list) (s := d) :=
  (viewAt x d ps u xs v s).map Report.title
def good := Title.acquired (splitAt gift.right m 10000)
def price (x : File) (d : Nat) (ps : Entries := []) :=
  (viewAt x d ps).map fun z =>
    z.statementOfPayments.map fun p => (p.obligation.bond.object,p.paid,p.left,p.matured)

theorem three :
    fate gift 5=some good ∧ fate sold 5=some good ∧ fate traded 5=some good ∧
    price gift 10=some none ∧ price sold 10 [payIn]=some (some (.money 1,7000,0,0)) ∧
    price sold 5=some (some (.money 1,0,7000,0)) ∧
    price traded 5=some (some (.thing 1,0,7000,0)) ∧
    price traded 7=some (some (.thing 1,0,7000,7000)) ∧
    price sold 10 [payIn 5000]=some (some (.money 1,5000,2000,2000)) ∧
    price traded 10 [payIn]=none ∧ price sold 10 [payIn 7000 (.thing 1)]=none ∧
    price gift 10 [payIn]=none ∧ price sold 10 [payIn 7001]=none ∧
    price sold 10 [payIn 3000,payIn 3000]=none := by
  repeat' first | apply And.intro | rfl

theorem consent :
    fate {gift with assent:=none} 10=none ∧
    fate {gift with assent:=some sold.offer} 10=none ∧
    fate {sold with consent:={sold.consent with willTake:=false}} 10=none ∧
    fate {sold with consent:={sold.consent with willGive:=false}} 10=none ∧
    fate {sold with consent:={sold.consent with toParty:=5}} 10=none ∧
    fate {sold with m:={m with old:=4}} 10=none ∧
    fate sold 10 [{payIn with deal:=17}]=none ∧
    fate sold 10 [{payIn with what:={payIn.what with giver:=2}}]=none ∧
    fate sold 10 [{payIn with what:={payIn.what with recipient:=2}}]=none ∧
    fate sold 10 [{payIn with time:=⟨5,0⟩}]=none ∧
    fate sold 10 [{payIn with time:=⟨10,4⟩}]=none := by
  repeat' first | apply And.intro | rfl

theorem bad :
    fate sold 4 [] defect [] .list 25=none ∧
    fate sold 7 [] defect=some .pending ∧ fate gift 7 [] defect=some .pending ∧
    fate sold 10 [payIn] defect [cs]=some (.invalid (.due 7000 5)) ∧
    fate sold 10 [payIn 3000] defect [cs]=some (.invalid (.due 3000 5)) ∧
    fate gift 10 [] defect [cs]=some (.invalid (.due 0 5)) ∧
    fate sold 10 [payIn] defect [cs] .together=some (.invalid .outside) ∧
    fate traded 10 [payIn 7000 (.thing 1)] defect [cs]=some .invalidBarter ∧
    fate gift 10 [] {defect with failure:=.conflict}=some .conflict ∧
    fate gift 10 [] {defect with failure:=.unknown}=some .pending ∧
    fate gift 10 [] {defect with about:={m with next:=9}}=some .pending ∧
    fate sold 10 [payIn] {defect with contract:=24}=some .pending ∧
    fate sold 10 [payIn] {defect with ground:=87} [cs]=some (.invalid (.due 7000 0)) ∧
    fate sold 10 [payIn] clear [cs]=some good := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Exchange.Trials
