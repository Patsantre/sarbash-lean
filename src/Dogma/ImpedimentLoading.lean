import Dogma.ImpedimentCredit
import Dogma.ImpedimentCounter



set_option autoImplicit false
namespace Dogma.Impediment.Price.Loading

structure Docket where
  contract : Sale
  event : Loss
  act : Action
  duty : Bond
  helper : Person
  instructed : Moment
  finding : Redress.Fault.Finding
  seen : Moment
  deriving Repr, DecidableEq

def proper (f : Docket) :=
  let x := f.act.representative
  applies f.contract f.event f.seen && Counter.remainsDue f.contract f.event && f.duty==f.event.b && f.helper==x.who &&
  x.role==Redress.Cooperate.Role.mandate && Redress.Cooperate.related f.event.b x &&
  f.act.event==f.event.when && f.contract.owed.formed.through f.instructed &&
  f.instructed.earlier f.act.event && f.act.event.through f.finding.atTime &&
  f.act.event.through x.notResponsible.atTime &&
  f.contract.paid.all fun e => e.time != f.event.when



def supported (f : Docket) :=
  let fault := Redress.Fault.visible f.finding f.seen
  let free := Redress.Fault.visible f.act.representative.notResponsible f.seen
  match fault,free with
  | .conflict,_ | _,.conflict | .yes,.yes => Evidence.conflict
  | .no,_ | _,.yes => .no
  | .yes,.no => .yes
  | _,_ => .unknown

def finding (v : Agency) (f : Docket) :=
  if supported f=.conflict then Evidence.conflict
  else if charge v f.event f.act then supported f else Evidence.no

def decision (v f) :=
  if proper f then
    match finding v f with
    | .yes => some (receipts f.contract f.event).credited
    | .no => some 0
    | _ => none
  else none

theorem confirmed (f) : supported f=.yes ↔
    Redress.Fault.visible f.finding f.seen=.yes ∧
    Redress.Fault.visible f.act.representative.notResponsible f.seen=.no := by
  unfold supported
  cases Redress.Fault.visible f.finding f.seen <;>
    cases Redress.Fault.visible f.act.representative.notResponsible f.seen <;> decide
theorem disputed (v f) (h : supported f=.conflict) : decision v f=none := by
  simp [decision,finding,h]

theorem positive (v f n) (h : 0<n) : decision v f=some n ↔
    proper f=true ∧ Imputed v f.event f.act ∧
    Redress.Fault.visible f.finding f.seen=.yes ∧
    Redress.Fault.visible f.act.representative.notResponsible f.seen=.no ∧
    (receipts f.contract f.event).credited=n := by
  rw [← agency]
  have a := confirmed f
  have b : 0≠n := by omega
  rw [← @and_assoc (Redress.Fault.visible f.finding f.seen=.yes) _ _,← a]
  cases p : proper f <;> cases k : charge v f.event f.act <;> cases m : supported f <;>
    simp [decision,finding,p,k,m,b]

def risk : Risk := ⟨false,true,false⟩
def compare (v : Agency) (f : Docket) (z : Redress.Loss) (common : Nat) := do
  let retained ← decision v f
  if finding v f=Evidence.yes then
    let n ← OffsetPrice.award f.contract f.event f.seen risk z common
    some (retained,n)
  else none

theorem preventDouble (v f z common retained n)
    (h : compare v f z common=some (retained,n)) :
    proper f=true ∧ finding v f=.yes ∧ retained=(receipts f.contract f.event).credited ∧
      common≤retained ∧ common≤z.units ∧
      (∃ p, damages f.contract.owed f.event f.seen risk .creditor z f.contract.paid=some p ∧
        n=p-common) := by
  cases k : proper f <;> cases l : finding v f <;>
    simp [compare,decision,k,l,bind,Option.bind_eq_some] at h
  obtain ⟨q,rfl⟩ := h
  obtain ⟨u,d,a,b,r⟩ := (OffsetPrice.award_iff ..).mp q
  obtain ⟨_,_,_,_,_,w,c⟩ := (OffsetPrice.available_iff ..).mp d
  exact ⟨rfl,rfl,rfl,c ▸ a,b,_,w,r⟩
end Dogma.Impediment.Price.Loading
