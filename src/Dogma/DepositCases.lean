import Dogma.DepositIncome
import Dogma.DepositGrounds

set_option autoImplicit false
namespace Dogma.Deposit.Trials

def offer (yes : Bool) : Offer :=
  ⟨Venue.pay,⟨50,17,⟨4,2⟩,⟨7,10,20,.money 1,100⟩⟩,21,⟨4,2⟩,true,!yes,yes⟩
theorem seller_blocks : excused (offer false) = true ∧
    titleByDirectPayment (offer false) true = false ∧ titleByDirectPayment (offer true) true = true ∧
    excused {offer false with site:=11} = false ∧ excused {offer false with canPay:=false} = false := by
  decide

def act (f : File) (uid day pos : Nat) (m : Move) : Step :=
  let pair := route f m
  ⟨uid,f.debt.deal,⟨day,pos⟩,⟨1,f.debt.key,pair.1,pair.2,m⟩⟩
def advise (f : File) := act f 2 6 1 .told
def right (f : File) := act f 3 7 1 .clear
def sent (f : File) := act f 4 7 2 .sent
def demandAt (f : File) := act f 5 8 1 (.request 4)
def here (f : File) := act f 6 8 2 .arrives
def disburse (f : File) (k : Payee) (pos := 3) :=
  act f (if k == .seller then 7 else 8) 8 pos (.paid k f.debt.object f.debt.units)

def bothSides (f : File) := [right f,sent f,demandAt f,here f]
def splitPath (f : File) (k : Payee) := bothSides f ++ [disburse f k]
def endDay (n : Nat) : Moment := ⟨n,10⟩
def view (f : File) (xs : Tape) (t : Moment) := check f (tender f) xs t
def value (f : File) (xs : Tape) (t : Moment) := (view f xs t).map (settled f)
def title (key : Key) := act realty 9 7 5 (.title key)
def apartment (key : Key) (k : Payee) :=
  [sent realty,title key,demandAt realty,here realty,disburse realty k]

theorem deposit_status :
    byLaw money = true ∧ compulsory money = false ∧
    effect money {tender money with accepted:=false} moment = false ∧
    effect proceeds (tender proceeds) moment = false ∧
    effect money (tender proceeds) moment = true ∧
    value money [] moment = some 100 ∧ has [] .told = false ∧
    value money [advise money] (endDay 6) = some 100 ∧
    view money [] ⟨5,0⟩ = none ∧ view proceeds [] moment = none := by decide

theorem alone :
    permits money [] = false ∧ permits money [right money] = true ∧
    view money [here money,disburse money .seller] (endDay 8) = none ∧
    view money [sent money,disburse money .buyer] (endDay 8) = none ∧
    view money [demandAt money,disburse money .buyer] (endDay 8) = none ∧
    view money [sent money,demandAt money,disburse money .buyer] (endDay 8) = some (.out .buyer) := by
  decide

theorem two_histories :
    view money (splitPath money .buyer) ⟨8,2⟩ = some .held ∧
    view money (splitPath money .seller) ⟨8,2⟩ = some .held ∧
    value money (splitPath money .buyer) ⟨8,1⟩ = some 100 ∧
    value money (splitPath money .buyer) ⟨8,3⟩ = some 0 ∧
    value money (splitPath money .seller) ⟨8,3⟩ = some 100 ∧
    view money (splitPath money .seller ++ [disburse money .buyer 4]) (endDay 8) = none ∧
    view money (splitPath money .buyer ++ [disburse money .seller]) (endDay 8) = none := by decide

def diverted (f : File) (e : Step) :=
  {e with what:={e.what with towards:=f.office.who}}
theorem refusal :
    view money [diverted money (advise money)] (endDay 8) = none ∧
    view money [right money,here money,diverted money (disburse money .seller)] (endDay 8) = none ∧
    view money [right money,here money,act money 8 8 3 (.paid .seller (.money 1) 90)] (endDay 8) = none ∧
    view money [{advise money with what:={(advise money).what with account:=2}}] (endDay 8) = none ∧
    view money [{advise money with deal:=16}] (endDay 8) = none := by decide

theorem registered :
    compulsory realty = true ∧ byLaw realty = false ∧ value realty [] moment = some 100 ∧
    permits realty [] = false ∧ permits realty [title 80] = true ∧
    view realty (apartment 80 .seller) (endDay 8) = some (.out .seller) ∧
    view realty (apartment 81 .seller) (endDay 8) = none ∧
    view realty (apartment 81 .buyer) (endDay 8) = some (.out .buyer) ∧
    view realty [here realty,disburse realty .seller,act realty 9 8 4 (.title 80)] (endDay 8) = none := by decide

theorem five :
    fits (tender money) .text (.out .buyer) ⟨1,5,5,0⟩ = true ∧
    fits (tender money) .text (.out .seller) ⟨1,5,0,5⟩ = false ∧
    follows .text (.out .seller) = .unstated ∧ fits (tender money) .author (.out .seller) ⟨1,5,0,5⟩ = true ∧
    fits (tender money) .author (.out .seller) ⟨1,5,1,4⟩ = false ∧
    fits (tender money) .author (.out .seller) ⟨1,5,0,7⟩ = false ∧
    fits (tender money) .author .held ⟨1,5,0,0⟩ = true := by decide

def path (k notice : Nat) : Tape :=
  (if notice == 1 then [advise money] else []) ++
    (if k == 1 then [right money,here money,disburse money .seller]
    else [sent money,demandAt money,disburse money .buyer])

def archive (day m k notice : Nat) := do
  let p ← view money (path k notice) (endDay day)
  let r := if m == 0 then Reading.author else .text
  let income : Yield := match follows r p with
    | .given .buyer => ⟨1,7,7,0⟩
    | .given .seller => ⟨1,7,0,7⟩
    | _ => ⟨1,7,0,0⟩
  if fits (tender money) r p income then some (settled money p, income) else none

theorem offscreen :
    archive 8 0 1 0 = some (100,⟨1,7,0,7⟩) ∧ archive 8 1 1 0 = some (100,⟨1,7,0,0⟩) ∧
    archive 8 1 0 0 = some (0,⟨1,7,7,0⟩) ∧ archive 7 0 0 1 = some (100,⟨1,7,0,0⟩) := by decide
end Dogma.Deposit.Trials

namespace Dogma.Deposit
def toNotify (f : File) (d : Contribution) (xs : Tape) (t : Moment) := do
  let _ ← check f d xs t
  if has (part xs t) .told then some none else some (some (f.office.who,f.debt.creditor))

theorem notify_iff (f : File) (d : Contribution) (xs : Tape) (t : Moment) (a b : Person) :
    toNotify f d xs t = some (some (a,b)) ↔
      (∃ p, Accounted f d xs t p) ∧ (¬∃ e ∈ part xs t, e.what.move = .told) ∧
      f.office.who = a ∧ f.debt.creditor = b := by
  rw [← has_iff]
  simp only [← check_iff]
  unfold toNotify
  cases check f d xs t <;> cases has (part xs t) .told <;> simp [bind,Option.bind]

open Trials in
theorem same_office :
    toNotify money (tender money) [advise money] moment = some (some (40,20)) ∧
    toNotify money (tender money) [advise money] (endDay 6) = some none ∧
    toNotify {money with office:=judicial true} (tender {money with office:=judicial true})
      [] moment = some (some (41,20)) := by decide

end Dogma.Deposit
