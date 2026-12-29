import Dogma.MovedAccrualDefence
import Dogma.CessionSilentTests

set_option autoImplicit false

namespace Dogma.Cession.MovedAccrual.Tests
open Mail.Trials (inbox letter payAt)
open InterestShare (Pair)
open Silent.Period (showAt)

def due : Moment := ⟨20,1⟩
def late : Moment := ⟨20,2⟩
def early : Moment := ⟨19,1⟩

def clear : Hearing :=
  ⟨⟨3,late,none,false,true,true⟩,⟨24,1⟩,⟨25,1⟩,true⟩

def sale (t : Moment) : Move := ⟨51,17,7,2,3,6,t⟩

def caseAt (principal paid : Nat) (t : Moment) : Loan :=
  let r := Cession.Trials.claim principal
  {file:={original:=r,box:=inbox [],earlier:=[payAt 27 3 paid 17 1],move:=sale t,
          bargain:=⟨3,6,true,true,principal-paid⟩,facts:={},limits:=Votes.Trials.plain}
   issued:=⟨1,1⟩
   relation:={bond:=r.b,debtor:=.household,creditor:=.commercialCompany,
              purpose:=.loan,contract:=.includeFee}
   rate:=⟨1,10⟩
   price:={key:=11}
   security:={key:=12}
   liability:={key:=13}
   guarantor:=9
   securedKey:=7
   cap:=principal
   remedy:=.fine 4
   attributable:=true}

def old (t : Moment) (paid := 20) := caseAt 100 paid t
def display (x : Loan) (h := clear) :=
  (evaluate x h x.file.move.date).map fun r =>
    (r.acquired.b.units,r.companions.map fun y => (y.term.key,y.amount))

theorem original :
    display (old early) = some (80,[(11,some 8),(12,none)]) ∧
    display (old due) = some (80,[(11,some 8),(12,none)]) ∧
    display (old late) = some (80,[(11,some 8),(12,some 80),(13,some 4)]) ∧
    display (old early) = showAt 20 early ∧
    display (old due) = showAt 20 due ∧ display (old late) = showAt 20 late ∧
    display (old late 40) = showAt 40 late ∧
    display (old late 40) = some (60,[(11,some 6),(12,some 60),(13,some 4)]) ∧
    display (old late 41) = none ∧ display (old late 100) = none := by
  repeat' first | apply And.intro | rfl

def payment (n : Nat) (t : Moment) (who := 6) : Item (InterestShare.Side × Delivery) :=
  ⟨62,17,t,.sold,⟨7,2,who,.money 1,n⟩⟩

def afterPay (n : Nat) (t : Moment) (who := 6) : Loan :=
  let x := caseAt 150 30 early
  {x with
    rate:=⟨1,6⟩,remedy:=.interest ⟨1,15⟩,cap:=50,
    file:={x.file with later:=[payment n t who],box:=inbox [letter x.file.move 3 19 2]}}

def own := afterPay 30 due

def amounts (p : Panel) :=
  (p.account.thenBase.total,p.useFee.units,p.sanction.units,p.cover.units,p.account.now.total)

def see (x : Loan) (t : Moment) (h := clear) :=
  (evaluate x h t).map fun r => amounts r.period

theorem exampleLoan :
    see own early = some (120,20,0,0,90) ∧
    see own due = some (90,15,0,0,90) ∧
    see own late = some (90,15,6,50,90) ∧
    (evaluate own clear late).map (fun r =>
      (r.companions.map (·.kind), r.period.useFee,r.period.sanction,r.period.cover,
       satisfy r.period 70 50)) =
      some ([.creditInterest,.guaranty],⟨11,.creditInterest,2,6,15⟩,
        ⟨13,.lateInterest,2,6,6⟩,⟨12,.guaranty,9,6,50⟩,(70,20,0)) ∧
    see {own with attributable:=false} late = some (90,15,0,50,90) ∧
    see (afterPay 120 due) late = some (0,0,0,0,0) ∧
    see (afterPay 120 ⟨20,3⟩) late = some (120,20,8,50,0) ∧
    see (afterPay 120 ⟨20,3⟩) ⟨20,3⟩ = some (0,0,0,0,0) := by
  repeat' first | apply And.intro | rfl


def keep (c : Bundle.Term) := {c with contract:=some .retain}
def mandate (c : Bundle.Term) := {c with law:=some .convey}
def reserve (c : Bundle.Term) := {c with law:=some .retain,contract:=some .convey}

def position (x : Loan) :=
  (evaluate x clear late).map fun r =>
    (r.acquired.terms.interestTerms,r.acquired.terms.security,r.companions.map (·.kind),
     r.period.useFee.holder,r.period.sanction.holder,r.period.cover.holder)

def overdue : Loan := {old late with remedy:=.interest ⟨1,20⟩}
def apart := {overdue with price:=keep overdue.price}
def normal := some (some 11,some 12,
  [Bundle.Link.creditInterest,.guaranty,.lateInterest],6,6,6)

theorem exceptions :
    position overdue = normal ∧
    position apart = some (none,some 12,[.guaranty,.lateInterest],3,6,6) ∧
    position {apart with price:=mandate apart.price} = normal ∧
    position {apart with price:={apart.price with valid:=false}} = normal ∧
    position {overdue with security:=reserve overdue.security} =
      some (some 11,none,[.creditInterest,.lateInterest],6,6,3) ∧
    position {overdue with liability:=keep overdue.liability} =
      some (some 11,some 12,[.creditInterest,.guaranty],6,3,6) ∧
    position {own with security:=keep own.security} =
      some (some 11,none,[.creditInterest],6,6,3) ∧
    position {own with liability:=reserve own.liability} =
      some (some 11,some 12,[.creditInterest,.guaranty],6,3,6) ∧
    display {old late with security:=keep (old late).security} =
      showAt 20 late .together true ∧
    see apart late = see overdue late := by
  repeat' first | apply And.intro | rfl



theorem noSubstitution :
    see (old late) late = see overdue late ∧
    position (old late) = some (some 11,some 12,[.creditInterest,.guaranty,.penalty],6,6,6) ∧
    (clauses (old late)).penalty = none ∧
    (clauses overdue).penalty.map (·.kind) = some .lateInterest ∧
    display {overdue with price:=overdue.security,security:=overdue.price} = none ∧
    display {overdue with liability:={key:=11}} = none ∧
    display {own with liability:={key:=12}} = none ∧
    display {own with liability:={key:=7}} = none ∧
    display {own with securedKey:=77} = none ∧
    display {own with guarantor:=6} = none ∧
    display {own with relation:={own.relation with bond:=(Cession.Trials.claim 99).b}} = none ∧
    display {own with relation:={own.relation with contract:=.excludeFee}} = none := by
  repeat' first | apply And.intro | rfl

def withFile (f : InterestShare.File) := {own with file:=f}

theorem rejected :
    display (withFile {own.file with bargain:={own.file.bargain with quantity:=119}}) = none ∧
    display (withFile {own.file with bargain:={own.file.bargain with quantity:=121}}) = none ∧
    display (withFile {own.file with bargain:={own.file.bargain with willGive:=false}}) = none ∧
    display (withFile {own.file with facts:={ban:=true}}) = none ∧
    display (withFile {own.file with move:={own.file.move with key:=77}}) = none ∧
    display (withFile {own.file with later:=[{payment 30 due with uid:=27}]}) = none ∧
    display (withFile {own.file with later:=[payment 30 early]}) = none ∧
    display (withFile {own.file with earlier:=[payAt 27 3 30 1 0]}) = none ∧
    see own ⟨25,2⟩ = none ∧ see own ⟨1,0⟩ = none ∧
    see (afterPay 31 due) late = none ∧
    see (afterPay 24 due) due = some (96,16,0,0,96) ∧
    see (afterPay 24 due) late = none := by
  repeat' first | apply And.intro | rfl

def obstacle := {clear with obstacle:={clear.obstacle with required:=true,untilTime:=some ⟨20,4⟩}}
def unproved := {obstacle with proved:=false}
def soldLater : Loan :=
  let x := caseAt 100 20 ⟨20,3⟩
  {x with
    remedy:=.interest ⟨1,20⟩,price:=keep x.price,
    file:={x.file with box:=inbox [letter x.file.move 3 21 1]}}

def impact (x : Loan) (h : Hearing) (t := late) :=
  (evaluate x h t).map fun r =>
    let p := r.period
    let b := parallel x h t p .damagesInterest
    (amounts p,p.account.elapsed,p.account.exempted,p.account.objection,b.objection)

def zero : Pair := ⟨0,0⟩

theorem c0290 :
    impact soldLater obstacle = some ((80,0,0,0,80),80,⟨80,0⟩,⟨80,0⟩,⟨0,80⟩) ∧
    impact soldLater unproved = some ((80,0,0,0,80),80,⟨80,0⟩,zero,zero) ∧
    impact soldLater {obstacle with obstacle:={obstacle.obstacle with ready:=false}} =
      some ((80,8,4,80,80),80,zero,zero,zero) ∧
    impact soldLater obstacle ⟨20,4⟩ = some ((80,8,4,80,80),80,zero,zero,zero) ∧
    display soldLater obstacle = some (80,[(12,none)]) ∧
    see (old late) late obstacle = some (80,0,0,0,80) ∧
    impact own obstacle = some ((90,15,6,50,90),90,zero,zero,zero) ∧
    impact own {obstacle with obstacle:={obstacle.obstacle with against:=6}} =
      some ((90,0,0,0,90),90,⟨0,90⟩,⟨0,90⟩,⟨0,90⟩) := by
  repeat' first | apply And.intro | rfl

theorem paymentTime :
    see own ⟨16,1⟩ = some (150,25,0,0,90) ∧
    see own ⟨17,1⟩ = some (120,20,0,0,90) ∧
    see (afterPay 30 late) late = some (90,15,6,50,90) ∧
    see (afterPay 30 ⟨20,3⟩) late = some (120,20,8,50,90) ∧
    see (afterPay 30 due 3) late = some (120,20,8,50,120) ∧
    see (afterPay 30 ⟨19,2⟩ 3) late = none ∧
    see (withFile {own.file with box:=inbox [],later:=[payment 30 due 3]}) late =
      some (90,15,6,50,90) := by
  repeat' first | apply And.intro | rfl



def finalOnly (x : Loan) :=
  (evaluate x clear late).map fun r => (r.acquired,r.period.account.now)

theorem cannotRecover :
    ¬∃ f : Option (Right × InterestShare.Base) → Option (Nat × Nat), ∀ x : Loan,
      f (finalOnly x) = (evaluate x clear late).map
        (fun r => (r.period.useFee.units,r.period.sanction.units)) := by
  rintro ⟨f,g⟩
  have a := g (afterPay 30 late)
  have b := g (afterPay 30 ⟨20,3⟩)
  have e : finalOnly (afterPay 30 late) = finalOnly (afterPay 30 ⟨20,3⟩) := rfl
  rw [e] at a
  have absurd : some ((15,6) : Nat × Nat) = some (20,8) := a.symm.trans b
  contradiction

theorem noImmediateCall :
    ¬∃ f : Option Key → Nat, ∀ t : Moment, ∀ r,
      evaluate own clear t = some r → f r.acquired.terms.security = r.period.cover.units := by
  rintro ⟨f,g⟩
  cases d : evaluate own clear due with
  | none =>
    have e := exampleLoan.2.1
    simp [see,d] at e
  | some u =>
    cases l : evaluate own clear late with
    | none =>
      have e := exampleLoan.2.2.1
      simp [see,l] at e
    | some v =>
      have a := g due u d
      have b := g late v l
      have i : (evaluate own clear due).map (fun r => (r.acquired.terms.security,
          r.period.cover.units)) = some (some 12,0) := rfl
      have j : (evaluate own clear late).map (fun r => (r.acquired.terms.security,
          r.period.cover.units)) = some (some 12,50) := rfl
      simp [d,l] at i j
      rw [i.1,i.2] at a
      rw [j.1,j.2] at b
      exact (by decide : (0:Nat) ≠ 50) (a.symm.trans b)




def unnamed (recipient : Person) :=
  let q := Silent.Period.request early
  let r := Cession.Trials.claim 100
  let subsequent : Item Delivery := ⟨88,17,due,⟨7,2,6,.money 1,20⟩⟩
  (prepare q r (inbox []) [payAt 27 recipient 20 17 1] [subsequent] {}
    Votes.Trials.plain).bind fun f =>
      (evaluate {old early with file:=f} clear late).map fun z =>
        (z.acquired.b.units,amounts z.period)

theorem fromReference :
    unnamed 3 = some (80,60,6,4,60,60) ∧
    unnamed 8 = some (100,80,8,4,80,80) ∧
    (atFiling (afterPay 120 ⟨20,3⟩) clear).map (fun r =>
      (amounts r.period,r.companions.map (·.kind))) =
        some ((0,0,0,0,0),[.creditInterest,.guaranty]) := by
  repeat' first | apply And.intro | rfl

theorem witness :
    ∃ r, Allowed own clear late r ∧
      Collect r.period.useFee 6 2 15 ∧ Collect r.period.sanction 6 2 6 ∧
      Collect r.period.cover 6 9 50 ∧ ¬Collect r.period.cover 6 2 50 ∧
      ¬Collect r.period.useFee 3 2 15 ∧
      ∀ a, Allowed own clear late a → a = r := by
  have e : (evaluate own clear late).map (fun r =>
      (r.period.useFee,r.period.sanction,r.period.cover)) =
      some (⟨11,.creditInterest,2,6,15⟩,⟨13,.lateInterest,2,6,6⟩,⟨12,.guaranty,9,6,50⟩) := rfl
  cases d : evaluate own clear late with
  | none => simp [d] at e
  | some r =>
    refine ⟨r,(evaluate_iff ..).mp d,?_⟩
    simp only [d,Option.map,Option.some.injEq,Prod.mk.injEq] at e
    simp only [Collect,e.1,e.2.1,e.2.2]
    have only : ∀ a, Allowed own clear late a → a = r :=
      fun a ha => Option.some.inj (((evaluate_iff ..).mpr ha).symm.trans d)
    exact ⟨by decide,by decide,by decide,by decide,by decide,only⟩

end Dogma.Cession.MovedAccrual.Tests
