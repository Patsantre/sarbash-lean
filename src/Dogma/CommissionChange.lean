import Dogma.CommissionTrade
import Dogma.CessionMailBridge




set_option autoImplicit false
namespace Dogma.ByLaw.Failure
open Assumption.Defence (Time)
abbrev Fact := Obligations.ClaimTransfer.Statutory.Evidence
abbrev Paid := Obligations.ClaimTransfer.Entry Key (Obligations.ClaimTransfer.Posting Key Person Object)
abbrev Sent := Obligations.ClaimTransfer.Entry Key (Obligations.DebtAssumption.Posting Key Person Object)
structure File where
  reference : Key
  deal : Deal
  agent : Person
  principal : Person
  right : Bond
  duty : Bond
  date : Time
  declared : Fact
  intended : Fact
  instruction : Fact
  opening : Time
  horizon : Time
  money : List Paid
  deliveries : List Sent


  beforeEntries : Bool

def grade (e : Fact) (seen : Time) :=
  match e.atTime seen with
  | some true => Evidence.yes
  | some false => .no
  | none => .unknown

theorem observed (e t) : grade e t=.yes ↔ e.atTime t=some true := by
  cases h : e.atTime t with
  | none => simp [grade,h]
  | some b => cases b <;> simp [grade,h]

def mandate (x : File) (s : Time) : Order :=
  ⟨x.deal,x.agent,x.principal,grade x.declared s,grade x.intended s,grade x.instruction s⟩

def eligible (x : File) (s : Time) :=
  let a := mandate x s
  a.insolvency==.yes && a.inHisInterest==.yes && a.follows==.yes

def Given (x : File) (s : Time) :=
  x.declared.atTime s=some true ∧ x.intended.atTime s=some true ∧ x.instruction.atTime s=some true

theorem facts (x s) : eligible x s=true ↔ Given x s := by
  simp [eligible,mandate,Given,observed,and_assoc]

def price (b : Bond) := match b.object with | .money _ => true | _ => false

def applicable (x : File) (s : Time) :=
  let a := mandate x s
  contractPair a x.right x.duty && price x.right && !price x.duty &&
    x.right.conduct==.doAct && x.duty.conduct==.doAct &&
    decide (0<x.right.units ∧ 0<x.duty.units) && x.opening.before x.date &&
    !x.horizon.before s && (match x.declared with
     | .decided true t => !t.before x.date
     | _ => true)

def before (x : File) (t : Time) := t.before x.date
def replaceAt (x : File) (t s : Time) :=
  !before x t && eligible x s

def Change (x : File) (t s : Time) := t.before x.date=false ∧ Given x s

theorem whenAt (x t s) : replaceAt x t s=true ↔ Change x t s := by
  simp [replaceAt,before,facts,Change]

def neither (x : File) (s : Time) :=
  [x.declared,x.intended,x.instruction].any fun e => e.atTime s==some false

def trigger (x : File) (s : Time) : Fact :=
  if eligible x s then .decided true s
  else if neither x s then .decided false s else .pending

theorem onDate (x s) : (trigger x s).atTime s=some true ↔ Given x s := by
  have h : s.before s=false := by simp [Obligations.Surety.Moment.before]
  rw [←facts]
  cases a : eligible x s <;> cases b : neither x s <;> simp [trigger,a,b,Obligations.ClaimTransfer.Statutory.Evidence.atTime,h]

theorem agreement (x s r v) (fit : applicable x s=true) :
    trade (mandate x s) x.right x.duty r v=
      some (Cession.replace x.right .creditor x.principal,Cession.replace x.duty .debtor x.principal)
      ↔ Given x s := by
  have scope : contractPair (mandate x s) x.right x.duty=true := by
    simp only [applicable,Bool.and_eq_true] at fit; exact fit.1.1.1.1.1.1.1.1
  rw [show x.principal=(mandate x s).principal from rfl,transferred]
  simp only [(contractPair_iff ..).mp scope,true_and]
  simp [mandate,Given,observed]

end Dogma.ByLaw.Failure
