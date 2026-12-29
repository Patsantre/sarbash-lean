import Dogma.PaymentBargain



set_option autoImplicit false
namespace Dogma.Reserve.PaymentBargain.Trials
open Refunds (Case History)
open Income (Inquiry)

def issue : Moment := ⟨1,3⟩
def born : Moment := ⟨2,2⟩
def day9 : Moment := ⟨9,0⟩
def last : Moment := ⟨10,0⟩
def past : Moment := ⟨10,1⟩

def missing : Case :=
  ⟨.automatic,.independent,
    ⟨⟨true,7,1,2,.money 1,77,81,last⟩,⟨7,1,2,.money 1,issue,20⟩,
      ⟨77,1,2,.money 1,13,.loss⟩,born,true,⟨7,82,last⟩,none⟩,none,.none⟩

def fired : Case := {missing with file:={missing.file with trigger:=⟨7,81,last⟩}}
def otherDebt (n : Nat) (t : Moment := last) : Redirect :=
  .agreed 78 ⟨78,1,2,.money 1,n,.payment⟩ t
def moved : Case := {missing with redirect:=otherDebt 6}
def used : Case := {fired with file:={fired.file with due:={fired.file.due with amount:=6,basis:=.scheduledPayment 0}}}
def future : Case := {used with file:={used.file with due:={used.file.due with basis:=.scheduledPayment 1}}}
def paid (n : Nat) : Item Refunds.Receipt := ⟨91,7,past,⟨77,2,1,.money 1,n,true⟩⟩
def ask (a : Case) (s : Interest.Term := .silent) : Inquiry := ⟨a,1,s,2,false,false,false⟩
def unknown : Negotiation := ⟨none,false,none,none,false⟩

def debt (a : Case) (xs : History := []) (t : Moment := past) :=
  (assess (ask a) xs t unknown).map fun r =>
    (r.income.fund.detail,r.initial,r.income.fund.paid,r.noGround,r.explanation)

def due (n : Nat) := some (Duty.mk 2 1 n)
def allBack : Account := ⟨0,0,0,20,true⟩
def waiting : Account := ⟨0,0,20,0,false⟩
def residual : Account := ⟨6,0,0,14,true⟩


theorem deadline :
    debt missing [] day9 = some (waiting,none,0,0,none) ∧
    debt missing [] last = some (waiting,none,0,0,none) ∧
    debt missing = some (allBack,due 20,0,20,some (.author,20)) ∧
    debt fired = some (⟨13,0,0,7,true⟩,due 7,0,7,some (.extension,7)) ∧
    debt {fired with file:={fired.file with trigger:=⟨7,81,past⟩}} =
      some (allBack,due 20,0,20,some (.author,20)) ∧
    debt {missing with discharge:=some day9} [] day9 =
      some (allBack,due 20,0,20,some (.extension,20)) ∧
    debt {missing with discharge:=some ⟨2,1⟩} [] day9 = none ∧
    debt {missing with redirect:=.unknown} = none ∧
    debt {missing with redirect:=otherDebt 6 past} = none := by
  repeat' first | apply And.intro | rfl

theorem receipts :
    debt missing [paid 6] = some (allBack,due 20,6,14,some (.author,14)) ∧
    debt missing [paid 7] = some (allBack,due 20,7,13,some (.author,13)) ∧
    debt missing [paid 20] = some (allBack,due 20,20,0,none) ∧
    debt missing [paid 21] = none ∧
    debt missing [{paid 7 with time:=last}] = none ∧
    debt missing [{paid 7 with what:={(paid 7).what with recipient:=3}}] = debt missing ∧
    debt missing [{paid 7 with what:={(paid 7).what with received:=false}}] = debt missing := by
  repeat' first | apply And.intro | rfl



theorem fourteen :
    debt moved = some (⟨0,6,0,14,true⟩,due 14,0,14,some (.extension,14)) ∧
    debt used = some (residual,due 14,0,14,some (.extension,14)) ∧
    debt future = some (⟨6,0,14,0,false⟩,none,0,0,none) ∧
    debt {future with discharge:=some past} = debt used ∧
    debt {used with redirect:=otherDebt 4} =
      some (⟨6,4,0,10,true⟩,due 10,0,10,some (.extension,10)) ∧
    debt {used with redirect:=otherDebt 14} =
      some (⟨6,14,0,0,true⟩,none,0,0,none) ∧
    debt {used with redirect:=.unknown} = none := by
  repeat' first | apply And.intro | rfl

theorem residual_receipts :
    debt used [paid 5] = some (residual,due 14,5,9,some (.extension,9)) ∧
    debt used [paid 14] = some (residual,due 14,14,0,none) ∧
    debt used [paid 15] = none ∧ debt future [paid 5] = none ∧
    debt {used with file:={used.file with due:={used.file.due with amount:=21}}} =
      some (⟨20,0,0,0,false⟩,none,0,0,none) := by
  repeat' first | apply And.intro | rfl

def fee (x : Inquiry) (t : Moment := past) (xs : History := []) :=
  (assess x xs t unknown).map fun r =>
    (r.income.title,r.income.charge,r.income.fund.remaining,r.income.lateBasis)



theorem charges :
    fee (ask missing) = some (.exceptDeposit,some 0,20,false) ∧
    fee (ask missing .unknown) = some (.insufficient,none,20,false) ∧
    fee (ask missing .excludeFee) = some (.excluded,some 0,20,false) ∧
    fee (ask missing .includeFee) = some (.specialContract,some 18,20,false) ∧
    fee (ask missing .includeFee) issue = some (.specialContract,some 0,0,false) ∧
    (Income.answer (ask missing) [] past .paidUse).map
      (fun y => (y.title,y.charge,y.fund.remaining,y.lateBasis)) =
        some (.exceptDeposit,some 18,20,false) ∧
    fee {ask missing with overdue:=true} = some (.exceptDeposit,some 0,20,true) ∧
    fee {ask missing with currency:=2} = none ∧ fee (ask missing) ⟨1,1⟩ = none := by
  repeat' first | apply And.intro | rfl



theorem earlier_event :
    let a := {used with file:={used.file with trigger:=⟨7,81,⟨7,0⟩⟩}}
    fee {ask a .includeFee with perDay:=3} = some (.specialContract,some 18,14,false) ∧
    fee {ask a .includeFee with perDay:=2} = some (.specialContract,some 12,14,false) := by
  exact ⟨rfl,rfl⟩

def overdue : Inquiry := {ask used with overdue:=true}
theorem delay :
    fee (ask used) = some (.exceptDeposit,some 0,14,false) ∧
    fee (ask used .includeFee) = some (.specialContract,some 18,14,false) ∧
    fee overdue = some (.exceptDeposit,some 0,14,true) ∧
    fee {overdue with contract:=.includeFee} = some (.specialContract,some 18,14,true) ∧
    fee {overdue with penalty:=true} = some (.exceptDeposit,some 0,14,false) ∧
    fee {overdue with penalty:=true,excepted:=true} = fee overdue ∧
    fee overdue past [paid 5] = some (.exceptDeposit,some 0,9,true) ∧
    fee overdue past [paid 14] = some (.exceptDeposit,some 0,0,false) ∧
    fee {overdue with contract:=.unknown} = some (.insufficient,none,14,true) := by
  repeat' first | apply And.intro | rfl



def comparison (rate : Option Nat) : Negotiation :=
  ⟨some ⟨100,100⟩,true,some ⟨3,rate⟩,some 18,true⟩
def free := ask used
def agreed := ask used .includeFee
def figures (x : Inquiry) (b : Negotiation) :=
  (assess x [] past b).map fun r =>
    (r.income.charge,r.priceDelta,r.otherBenefit,r.beforeUseFee,r.afterUseFee,r.income.lateBasis)

theorem price_and_delay :
    figures free unknown = some (some 0,none,none,none,none,false) ∧
    figures agreed unknown = some (some 18,none,none,none,none,false) ∧
    figures free (comparison none) = some (some 0,some 0,none,none,none,false) ∧
    figures agreed (comparison none) = some (some 18,some 0,none,none,none,false) ∧
    figures free (comparison (some 0)) = some (some 0,some 0,some 0,some (-18),some (-18),false) ∧
    figures agreed (comparison (some 0)) = some (some 18,some 0,some 0,some (-18),some 0,false) ∧
    figures overdue (comparison (some 0)) = some (some 0,some 0,some 0,some (-18),some (-18),true) ∧
    figures {agreed with overdue:=true} (comparison (some 0)) =
      some (some 18,some 0,some 0,some (-18),some 0,true) := by
  repeat' first | apply And.intro | rfl

theorem pricing :
    figures free (comparison (some 6)) = some (some 0,some 0,some 18,some 0,some 0,false) ∧
    figures agreed (comparison (some 6)) = some (some 18,some 0,some 18,some 0,some 18,false) ∧
    figures (ask used .unknown) (comparison (some 6)) =
      some (none,some 0,some 18,some 0,none,false) ∧
    figures free {comparison (some 0) with prices:=some ⟨100,82⟩} =
      some (some 0,some 18,some 0,some 0,some 0,false) ∧
    figures free {comparison (some 0) with prices:=some ⟨100,105⟩} =
      some (some 0,some (-5),some 0,some (-23),some (-23),false) ∧
    figures free {comparison (some 0) with prices:=some ⟨100,82⟩,comparable:=false} =
      some (some 0,some 18,some 0,none,none,false) ∧
    figures free {comparison (some 6) with additive:=false} =
      some (some 0,some 0,some 18,none,none,false) ∧
    figures free {comparison none with other:=some ⟨0,none⟩} =
      figures free (comparison (some 0)) := by
  repeat' first | apply And.intro | rfl




theorem no_estimator :
    ¬ ∃ f : Nat → Int → Nat, ∀ (b : Negotiation) (q : Nat) (d : Int) (n : Nat) s w late,
      figures free b = some (some q,some d,some n,s,w,late) → f q d = n := by
  rintro ⟨f,h⟩
  have a := h (comparison (some 0)) 0 0 0 (some (-18)) (some (-18)) false (by rfl)
  have b := h (comparison (some 6)) 0 0 18 (some 0) (some 0) false (by rfl)
  omega


theorem witness :
    Specification agreed [paid 5] past (comparison (some 0))
      ⟨⟨⟨residual,2,1,5,9⟩,.specialContract,some 18,false⟩,due 14,9,
        some (.extension,9),some 0,some 0,some (-18),some 0⟩ :=
  (assess_iff ..).mp rfl

end Dogma.Reserve.PaymentBargain.Trials
