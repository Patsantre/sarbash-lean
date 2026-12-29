import Dogma.DepositEntry

set_option autoImplicit false
namespace Dogma.Deposit.Trials
open Parties

def moment : Moment := ⟨5,1⟩
def visit : Visit := ⟨Venue.pay,moment,21,[],[]⟩
def rep : Agent := ⟨⟨30,20,7,17,.valid⟩,⟨2,2⟩,none⟩
def notary : Office := ⟨40,.notary,false⟩
def judicial (law : Bool) : Office := ⟨41,.court,law⟩
def money : File := ⟨{visit:=visit,prevents:=[.absence]},none,notary,none⟩
def blocked : File := {money with context:={visit:=visit,evades:=true,prevents:=[.evasion]}}
def proceeds : File := {money with context:={visit:=visit}}
def paper := {money with
  security:=some 72
  context:={money.context with visit:={visit with claim:=Venue.setAddress (Venue.plain (.right 72) .residual) 21}}}
def another (o : Object) :=
  {money with context:={money.context with visit:={visit with claim:=Venue.plain o (.goods (.deliver 21))}}}
def whereTo : Nat → Office | 0 => notary | 1 => judicial true | _ => judicial false
def which : Nat → File | 1 => money | 2 => paper | _ => another (.thing 73)

def pact (f : File) (r : Release) : Pact :=
  ⟨f.debt.key,f.debt.deal,f.debt.debtor,f.debt.creditor,f.office.who,f.debt.object,true,⟨4,2⟩,r⟩
def promised (f : File) (r : Release) := {f with pact:=some (pact f r)}
def realty := promised proceeds (.title 80)
def tender (f : File) : Contribution :=
  ⟨⟨1,f.debt.deal,f.date,⟨f.debt.key,f.debt.debtor,f.office.who,f.debt.object,f.debt.units⟩⟩,
    f.debt.creditor,true⟩

def disable (f : File) (b : Bool) :=
  if b then f else {f with context:={f.context with prevents:=[]}}

def currency (o court obstruction : Nat) :=
  let f := disable {which o with office:=whereTo court} (obstruction == 1)
  creditedAtEntry f (tender f) ⟨10,0⟩

def onSite (k p : Bool) := (if k then [20] else []) ++ (if p then [30] else [])
def locations (k p : Bool) :=
  {money with context:={money.context with visit:={visit with present:=onSite k p,mandates:=[rep]}}}

def incapable (u p : Bool) :=
  {money with context:={visit:={visit with mandates:=if p then [rep] else []},unable:=u,prevents:=[.incapacity]}}
def conflict (r : Nat) (obvious : Bool) :=
  {money with context:={visit:=visit,issue:=.rivals r,evident:=obvious,prevents:=[.dispute]}}
def delay (e l : Bool) :=
  {money with context:={visit:=visit,evades:=e,overdue:=l,prevents:=[.evasion,.delay]}}

def reason (code obstacle x y : Nat) :=
  let f := match code with
    | 71 => locations (x == 1) (y == 1)
    | 72 => incapable (x == 1) (y == 1)
    | 73 => conflict x (y == 1)
    | _ => delay (x == 1) (y == 1)
  byLaw (disable f (obstacle == 1))

def arrangement (edition o venue agreed : Nat) :=
  let f := {which o with office:=whereTo venue}
  let g := disable (if agreed == 1 then promised f .simple else f) false
  edition == 0 && compulsory g

def maybeAgent (p : Evidence) :=
  Evidence.conclude p.options (fun b => byLaw (locations false b))

theorem agency_iff (p : Evidence) (x : Bool) :
    (maybeAgent p).allows x = true ↔ ∃ b, p.allows b = true ∧
      Statutory (locations false b) = (x = true) := by
  have ext (v w : Bool) : v = w ↔ ((v = true) = (w = true)) := by
    simp [eq_iff_iff]
  simp only [maybeAgent,Evidence.conclude_iff,Evidence.option_iff,← propext (byLaw_iff _)]
  exact exists_congr fun b => and_congr_right' (ext _ _)

def withAgent (a : Agent) :=
  {money with context:={money.context with visit:={visit with present:=[30],mandates:=[a]}}}
def hindrance (f : File) (u : Bool) := {f with context:={f.context with ready:=u}}

theorem missing :
    byLaw (locations false false) = true ∧ byLaw (locations true false) = false ∧
    byLaw (locations false true) = false ∧ byLaw (withAgent rep) = false ∧
    byLaw (withAgent {rep with endedAt:=some moment}) = true ∧
    byLaw (withAgent {rep with endedAt:=some ⟨5,2⟩}) = false ∧
    byLaw (withAgent {rep with paper:={rep.paper with capacity:=.forged}}) = true ∧
    byLaw (withAgent {rep with paper:={rep.paper with which:=8}}) = true ∧
    byLaw {money with context:={money.context with visit:={visit with site:=22}}} = false ∧
    maybeAgent .unknown = .unknown ∧ maybeAgent .no = .yes ∧ maybeAgent .yes = .no ∧
    maybeAgent .conflict = .conflict ∧
    byLaw (incapable true false) = true ∧ byLaw (incapable true true) = false ∧
    byLaw {money with context:={visit:={visit with mandates:=[rep]},unable:=true,prevents:=[.absence,.incapacity]}} = true ∧
    byLaw (conflict 20 true) = false ∧ byLaw (conflict 21 false) = false ∧
    byLaw (conflict 21 true) = true ∧
    byLaw {money with context:={visit:=visit,issue:=.missingTransfer,evident:=true,prevents:=[.dispute]}} = true ∧
    byLaw (disable blocked false) = false ∧ byLaw (hindrance blocked false) = false ∧
    grounds (delay true true).context = [.evasion,.delay] ∧
    creditedAtEntry (delay true true) (tender money) moment = 100 := by
  repeat' first | apply And.intro | rfl

theorem offices :
    access money = true ∧ compulsory money = false ∧ access proceeds = false ∧
    byLaw {money with office:=judicial false} = false ∧
    byLaw {money with office:=judicial true} = true ∧
    byLaw paper = true ∧ byLaw {paper with security:=some 71} = false ∧
    byLaw (another (.thing 2)) = false ∧ byLaw (another (.work 2)) = false ∧
    byLaw (another (.service 2)) = false ∧ compulsory realty = true ∧ byLaw realty = false ∧
    release realty = .title 80 ∧ compulsory (promised proceeds .simple) = true ∧
    compulsory (promised proceeds (.other 1)) = true ∧
    compulsory (promised {money with office:=judicial true} .simple) = false ∧
    byLaw (promised {money with office:=judicial true} .simple) = true ∧
    compulsory {realty with pact:=some {pact proceeds .simple with debt:=8}} = false ∧
    compulsory {realty with pact:=some {pact proceeds .simple with office:=42}} = false ∧
    compulsory {realty with pact:=some {pact proceeds .simple with creditor:=21}} = false ∧
    compulsory {realty with pact:=some {pact proceeds .simple with active:=⟨5,2⟩}} = false ∧
    deposited proceeds (tender proceeds) = true ∧ effect proceeds (tender proceeds) moment = false ∧
    creditedAtEntry realty {tender realty with accepted:=false} moment = 0 ∧
    creditedAtEntry realty (tender realty) ⟨5,0⟩ = 0 ∧
    creditedAtEntry realty (tender realty) moment = 100 := by
  repeat' first | apply And.intro | rfl

end Dogma.Deposit.Trials
