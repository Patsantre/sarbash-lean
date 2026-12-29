import Dogma.WorkPromiseTransfer

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
namespace Dogma.Personal.WorkPromise.Tests
open Promise

def job : Bond := ⟨7,11,27,.agreement,0,1,.doAct,.work 12,1⟩
def deed : Cover :=
  {Window.lossCover with
    guaranty := {Window.lossCover.guaranty with
      activeOn := fun day => decide (day ≤ 4), effectiveFrom := 2, totalPaymentLimit := some 9}
    words := .name (.work 12)
    catalogue := [job]}
def terms : Replacement.Attributes := ⟨⟨3,3⟩,some 30,some 31⟩
def claim : Claim :=
  ⟨⟨⟨job,⟨0,1⟩,some ⟨3,2⟩⟩,job,1,9,.damages⟩,⟨3,1⟩,.yes,terms,⟨3,4⟩⟩
def day : Moment := ⟨4,1⟩
def pay (n : Nat) : Payment :=
  ⟨⟨55,11,day,⟨100,2,1,.money 1,n⟩⟩,.damages,.surety job 2⟩
def bill (n : Nat) : Suit := ⟨1,2,100,7,.money 1,n⟩
def cash (creditor units : Nat) : Bond := ⟨7,11,27,.agreement,0,creditor,.doAct,.money 1,units⟩


def full : Result :=
  ⟨bill 9,⟨⟨0,0⟩,0,0⟩,
    .expense (.surety job 2) ⟨100,⟨55,11,day,⟨7,2,1,.money 1,9⟩⟩,9⟩,
    ⟨⟨cash 1 0,.ordinary,terms⟩,⟨cash 2 9,.ordinary,terms⟩,100,day⟩⟩

theorem nine :
    ask deed claim = some (bill 9) ∧
    evaluate deed claim (pay 9) {} ⟨4,0⟩ = none ∧
    evaluate deed claim (pay 9) {} day = some full ∧
    evaluate deed claim (pay 9) {} ⟨5,0⟩ = some full ∧
    job.object ≠ full.share.acquired.b.object ∧ job.units = 1 ∧
    full.share.acquired.b.units = 9 := by
  repeat' first | apply And.intro | rfl | decide

theorem admissible : Facts deed claim (pay 9) {} day :=
  (possible_iff ..).mp ⟨full,nine.2.2.1⟩

def amounts (n : Nat) (c := deed) (h := claim) (g : Rules := {}) :=
  (evaluate c h (pay n) g day).map fun z =>
    (z.request.qty,z.share.prior.b.units,z.share.acquired.b.units,
      z.balance.debt.free,z.balance.excessP)

def cap (n : Option Nat) (used := 0) : Cover :=
  {deed with guaranty:={deed.guaranty with totalPaymentLimit:=n},spent:=used}
def size (n : Nat) := {claim with debt:={claim.debt with due:=n}}

theorem volume :
    amounts 0 = none ∧ amounts 4 = some (9,5,4,5,0) ∧
    amounts 9 = some (9,0,9,0,0) ∧ amounts 10 = some (9,0,9,0,1) ∧
    amounts 8 (cap (some 7) 2) = some (5,4,5,0,3) ∧
    amounts 1 (cap (some 7) 6) = some (1,8,1,0,0) ∧
    amounts 9 (cap (some 7) 7) = none ∧ amounts 9 (cap (some 7) 8) = none ∧
    amounts 9 (cap none) = some (9,0,9,0,0) ∧
    amounts 9 deed (size 0) = none ∧ amounts 9 deed (size 1) = some (1,0,1,0,8) ∧
    amounts 9 deed (size 12) = some (9,3,9,0,0) ∧
    amounts 9 (cap none) (size 12) = some (12,3,9,3,0) := by
  repeat' first | apply And.intro | rfl

def atTime (u : Moment) := {pay 9 with event:={(pay 9).event with time:=u}}
def changed (i : Instrument) := {deed with guaranty:=i}

theorem time :
    ask deed {claim with cut:=⟨3,2⟩} = none ∧
    ask deed {claim with cut:=⟨3,3⟩} = some (bill 9) ∧
    ask deed {claim with workDue:=⟨3,3⟩} = none ∧
    ask deed {claim with debt:={claim.debt with file:={claim.debt.file with defaultAt:=none}}} = none ∧
    ask {deed with signed:=⟨3,5⟩} claim = none ∧
    ask (changed {deed.guaranty with effectiveFrom:=4}) claim = none ∧
    ask (changed {deed.guaranty with effectiveFrom:=3}) claim = some (bill 9) ∧
    ask (changed {deed.guaranty with activeOn:=fun d => d==4}) claim = none ∧
    evaluate deed claim (atTime claim.cut) {} day = none ∧
    (evaluate deed claim (atTime ⟨3,5⟩) {} day).isSome = true ∧
    evaluate (changed {deed.guaranty with activeOn:=fun d => d==3}) claim (pay 9) {} day = none ∧
    (evaluate deed claim (atTime ⟨4,9⟩) {} ⟨4,9⟩).isSome = true ∧
    evaluate deed claim (atTime ⟨5,0⟩) {} ⟨5,0⟩ = none := by
  repeat' first | apply And.intro | rfl

def sends (d : Delivery) :=
  evaluate deed claim {pay 9 with event:={(pay 9).event with what:=d}} {} day
def wire := (pay 9).event.what

theorem payee :
    sends wire = some full ∧ sends {wire with recipient:=0} = none ∧
    sends {wire with recipient:=2} = none ∧ sends {wire with recipient:=3} = none ∧
    sends {wire with giver:=0} = none ∧ sends {wire with giver:=3} = none ∧
    sends {wire with forKey:=7} = none ∧ sends {wire with forKey:=101} = none ∧
    sends {wire with object:=.money 2} = none ∧
    sends {wire with object:=.work 12} = none ∧
    sends {wire with object:=.work 12,units:=1} = none ∧
    sends {wire with object:=.thing 12} = none ∧
    sends {wire with object:=.service 12} = none ∧
    sends {wire with object:=.right 7} = none := by
  repeat' first | apply And.intro | rfl

def issue (e : Evidence) : Exceptions.Clause := ⟨100,.statute,.title,true,e⟩
def rule (xs : List Exceptions.Clause) : Rules := {clauses:=xs}

theorem exceptions :
    amounts 9 deed claim (rule [issue .unknown]) = none ∧
    amounts 9 deed claim (rule [issue .yes]) = none ∧
    Exceptions.retains .literal deed.guaranty .title [issue .yes] = some false ∧
    Exceptions.retains .literal deed.guaranty .title [issue .unknown] = none ∧
    amounts 9 deed claim (rule [issue .no]) = some (9,0,9,0,0) ∧
    amounts 9 deed claim (rule [{issue .yes with target:=99}]) = some (9,0,9,0,0) ∧
    amounts 9 deed claim (rule [{issue .yes with question:=.documents}]) = some (9,0,9,0,0) ∧
    amounts 9 deed claim {kind:=.otherInseparable} = none ∧
    amounts 9 deed claim {limits:={statutoryBan:=true}} = none ∧
    amounts 4 deed claim {limits:={monetaryPartBan:=true}} = none ∧
    amounts 9 deed claim {limits:={monetaryPartBan:=true}} = some (9,0,9,0,0) := by
  repeat' first | apply And.intro | rfl

def replaceBoth (b : Bond) : Claim :=
  {claim with debt:={claim.debt with principal:=b,file:={claim.debt.file with debt:=b}}}
def charge (f : Cession.Funding) :=
  evaluate deed claim {pay 9 with funding:=f} {} day
def other : Bond := {job with deal:=12}
def another : Payment :=
  {pay 9 with funding:=.surety other 2,event:={(pay 9).event with deal:=12}}
def keyed := {deed with words:=.keys [7]}
def duplicated := {deed with catalogue:=[job,other]}

theorem substitution :
    charge (.pledger job 2) = none ∧ charge (.third true) = none ∧
    charge (.surety job 3) = none ∧ charge (.surety (cash 1 9) 2) = none ∧
    charge (.surety {job with units:=9} 2) = none ∧
    charge (.surety {job with basis:=.injury} 2) = none ∧
    charge (.surety {job with source:=28} 2) = none ∧
    charge (.surety {job with key:=8} 2) = none ∧
    charge (.surety other 2) = none ∧
    evaluate deed claim {pay 9 with event:={(pay 9).event with deal:=12}} {} day = none ∧
    evaluate deed claim {pay 9 with part:=.principal} {} day = none ∧
    evaluate deed claim {pay 9 with part:=.penalty} {} day = none ∧
    ask deed {claim with debt:={claim.debt with component:=.penalty}} = none ∧
    ask deed {claim with debt:={claim.debt with principal:=other}} = none ∧
    ask deed {claim with debt:={claim.debt with file:={claim.debt.file with debt:=other}}} = none ∧
    ask duplicated claim = none ∧ ask duplicated (replaceBoth other) = none := by
  repeat' first | apply And.intro | rfl




theorem replay :
    recover keyed (replaceBoth other).debt claim.cut = some (bill 9) ∧
    evaluate keyed claim (pay 9) {} day = some full ∧
    evaluate keyed (replaceBoth other) another {} day = none ∧
    evaluate deed (replaceBoth other) another {} day = none ∧
    ask keyed (replaceBoth {job with source:=28}) = none ∧
    ask keyed (replaceBoth {job with units:=9}) = none ∧
    ask keyed (replaceBoth {job with object:=.work 13}) = none ∧
    ask keyed (replaceBoth {job with basis:=.injury}) = none := by
  repeat' first | apply And.intro | rfl

theorem noReplay (h : Claim) (p : Payment) (g : Rules) (t : Moment)
    (otherDeal : h.debt.file.debt.deal ≠ 11) : evaluate deed h p g t = none := by
  cases e : evaluate deed h p g t with
  | none => rfl
  | some z =>
    have same := (fixed (active e).1 nine.1).2
    exact False.elim (otherDeal (congrArg Bond.deal same))



def newCase (b : Bond) := ask {keyed with catalogue:=[b]} (replaceBoth b)
theorem boundary :
    newCase job = some (bill 9) ∧
    newCase {job with basis:=.injury} = none ∧ newCase {job with units:=0} = none ∧
    newCase {job with conduct:=.abstain} = none ∧
    newCase {job with object:=.thing 12} = none ∧
    newCase {job with object:=.service 12} = none ∧ newCase (cash 1 9) = none ∧
    ask deed {claim with caused:=.unknown} = none ∧ ask deed {claim with caused:=.no} = none ∧
    ask (changed {deed.guaranty with covers:=Volume.debt}) claim = none ∧
    ask (changed {deed.guaranty with formation:=.oralAgreement}) claim = none ∧
    ask (changed {deed.guaranty with route:=.subsidiary}) claim = none ∧
    ask (changed {deed.guaranty with scope:=.specified 8}) claim = none ∧
    ask (changed {deed.guaranty with id:=7}) claim = none ∧
    ask (changed {deed.guaranty with surety:=0}) claim = none ∧
    ask (changed {deed.guaranty with creditor:=3}) claim = none := by
  repeat' first | apply And.intro | rfl

theorem modes :
    ask (cap none) claim = some (bill 9) ∧
    Natural.deliver (cap none) claim.debt.file claim.cut 1 ⟨.yes,.yes⟩ =
      some ⟨1,2,100,7,.work 12,1⟩ ∧
    Natural.deliver (cap none) claim.debt.file claim.cut 1 ⟨.no,.yes⟩ = none ∧
    evaluate (cap none) claim
      {pay 1 with event:={(pay 1).event with what:={wire with object:=.work 12, units:=1}}}
      {} day = none := by
  repeat' first | apply And.intro | rfl


def legacy (b : Bond) : Transfer.Fund :=
  ⟨deed.guaranty,true,⟨cash 1 9,.ordinary,terms⟩,⟨100,11,7,0,1,2,day⟩,
    ⟨100,⟨55,11,day,⟨7,2,1,.money 1,9⟩⟩,9⟩,0,b⟩
def oldTitle (b : Bond) :=
  Papers.convey .literal (legacy b) ⟨0,0,0,9,0⟩ ⟨0,0,0,9,0⟩ [] day

theorem sameControl (b : Bond) :
    compareOld deed claim (pay 9) {} day b = oldTitle b := rfl

theorem difference :
    recover deed claim.debt claim.cut = some (bill 9) ∧
    Transfer.Single.process deed claim.debt terms claim.cut day (pay 9).event = none ∧
    oldTitle job = none ∧ oldTitle {job with units:=9} = none ∧
    oldTitle (cash 1 1) = some ⟨0,cash 2 9,terms,day⟩ ∧
    oldTitle {cash 1 1 with basis:=.injury} = none ∧
    oldTitle {cash 1 1 with deal:=12} = none ∧
    compareOld deed claim (pay 4) {} day (cash 1 1) = some ⟨5,cash 2 4,terms,day⟩ ∧
    evaluate deed claim (pay 9) {} day = some full ∧
    full.cause = .expense (.surety job 2) (legacy job).paid ∧
    Transfer.Comparison.effect full.share = ⟨0,cash 2 9,terms,day⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.WorkPromise.Tests
