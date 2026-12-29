import Dogma.ThirdSliceBook
import Dogma.AbleRecipient



set_option autoImplicit false
namespace Dogma.Deposit.Third.Slice.Present
open Presence
open Foreign (Tender)

def Access (r : Approach) (f : File) :=
  Statutory f ∨ Base f ∧ Available f.subject f.office.kind f.office.authorizedCourt ∧
    f.context.ready=true ∧ Kind.absence ∈ f.context.prevents ∧ Here f.context.visit ∧
    (if r=.physical then NoOne f.context.visit else ¬ recipient f.context=true)

def debtorAt (r : Approach) (f : File) (t : Tender) :=
  t.frame.same && terms t && f.office.kind==.notary && permitsDeposit r f

def allow (r : Approach) (v : Foreign.Reading) (f : File) (t : Tender) :=
  joint f t && Foreign.must v t && f.office.kind==.notary && permitsDeposit r f

def Entitled (r : Approach) (v : Foreign.Reading) (f : File) (t : Tender) :=
  f.debt=t.frame.principal ∧ f.date=t.frame.proposal.time ∧
  f.office.who≠t.frame.proposal.what.giver ∧ t.frame.intact=true ∧
  Foreign.Proper t ∧ (∃ a, Foreign.Cause v t a) ∧ f.office.kind=.notary ∧ Access r f

theorem allow_iff (r v f t) : allow r v f t=true ↔ Entitled r v f t := by
  simp only [allow,joint,Entitled,Access,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    Foreign.required_iff,onFile,and_assoc]

theorem same (r v f t) (link : joint f t=true) (must : Foreign.must v t=true) :
    allow r v f t=debtorAt r f t := by
  have p := ((Foreign.required_iff ..).mp must).1
  have a := (Actor.same_iff ..).mpr p.2.1
  have n : terms t=true := by
    simpa [terms,Foreign.inFull,Instalments.required_iff,Foreign.parts] using p.2.2.2.2
  simp [allow,link,must,debtorAt,n,a]

theorem physical (v f t) : allow .physical v f t=enter v f t ∧
    debtorAt .physical f t=debtor f t := by
  simp [allow,debtorAt,reference,enter,debtor]

theorem rangeOf {r v f t} (h : allow r v f t=true) :
    0<t.frame.proposal.what.units ∧ t.frame.proposal.what.units≤f.debt.units := by
  obtain ⟨eq,_,_,_,p,_⟩ := (allow_iff ..).mp h
  rw [eq]
  exact ⟨p.2.1.1.2.2.2,p.2.1.2⟩

def obstacles (r : Approach) (x : Facts) :=
  if first r x && !ground x .absence then Kind.absence::grounds x else grounds x

def Obstacle (r : Approach) (x : Facts) (k : Kind) :=
  Reason x k ∨ k=.absence ∧ first r x=true

theorem obstacles_iff (r x k) : k ∈ obstacles r x ↔ Obstacle r x k := by
  unfold obstacles Obstacle
  rw [←ground_iff]
  by_cases h : k=.absence
  · subst k
    cases e : first r x <;> cases j : ground x .absence <;>
      simp [←ground_iff,grounds_iff,e,j]
  · split <;> simp [grounds_iff,←ground_iff,h]

def groundsAt (r v f t) :=
  if allow r v f t then combine (obstacles r f.context) (Foreign.grounds v t) else []

theorem allReasons (r v f t c k) :
    (c,k) ∈ groundsAt r v f t ↔ Entitled r v f t ∧ Foreign.Cause v t c ∧ Obstacle r f.context k := by
  cases h : allow r v f t <;>
    simp [groundsAt,←allow_iff,h,combine_iff,Foreign.grounds_iff,obstacles_iff]

theorem earlier (v f t) : groundsAt .physical v f t=reasons v f t := by
  simp [groundsAt,(physical ..).1,obstacles,literal,reasons]

end Dogma.Deposit.Third.Slice.Present
