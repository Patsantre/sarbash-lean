import Dogma.AuthorityTime
import Dogma.SuretyLimit
import Dogma.LoanHistory




set_option autoImplicit false
namespace Dogma.Accelerate.LoanDemand
open DemandTime Personal.Period Bilateral.History

def cause (v : Applies) (l : Loan) (k : Reason) :=
  match k with
  | .absent => l.obligationToSecure && l.securityNotProvided
  | .lost => l.lost && (v == Applies.worsening || !l.lenderResponsible)
  | .worse => l.worse && !l.lenderResponsible

theorem strict (l k) : cause .both l k=established l k := by cases k <;> rfl

theorem specific (v l k) : cause v l k=true ↔
    (k=.absent ∧ l.obligationToSecure=true ∧ l.securityNotProvided=true) ∨
    (k=.lost ∧ l.lost=true ∧ (v=.worsening ∨ l.lenderResponsible=false)) ∨
    (k=.worse ∧ l.worse=true ∧ l.lenderResponsible=false) := by
  cases k <;> simp [cause]

theorem all (v : Applies) (l : Loan) :
    accelerate v (l.obligationToSecure && l.securityNotProvided) l.lost l.worse
      l.lenderResponsible l.contractExcludes=true ↔
      l.contractExcludes=false ∧ ∃ k, cause v l k=true := by
  simp only [accelerate,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  apply and_congr_right
  intro _
  constructor
  · rintro ((q|q)|q)
    · exact ⟨.absent,(Bool.and_eq_true ..).mpr q⟩
    · exact ⟨.lost,by simpa only [cause,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] using q⟩
    · exact ⟨.worse,by simpa only [cause,Bool.and_eq_true,Bool.not_eq_true'] using q⟩
  · rintro ⟨k,q⟩
    cases k <;> simp only [cause,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at q
    · exact .inl (.inl q)
    · exact .inl (.inr q)
    · exact .inr q

theorem relevant (l k) (a : cause .both l k=true) (p : Principal l.terms.claim)
    (d : l.contractExcludes=false) : Can l := by
  refine ⟨p,d,?_⟩
  cases k <;> simp [cause] at a
  · exact .inl a
  · exact .inr ⟨.inl a.1,a.2⟩
  · exact .inr ⟨.inr a.1,a.2⟩

structure File where
  loan : Loan
  file : DealFile
  act : Item Defect
  request : Item Call
  paid : List (Item Delivery)
  deriving Repr, DecidableEq

def debt (f : File) := f.loan.terms.claim
def records (f : File) := f.file.issue :: f.paid

def isolated (f : File) (i : Nat) :=
  f.request.uid != i && f.act.uid != i && f.file.terms.all (fun z => z.uid != i)

def identity (f : File) :=
  f.request.uid != f.act.uid &&
  f.file.terms.all (fun z => z.uid != f.act.uid && z.uid != f.request.uid) &&
  (records f).all (fun e => isolated f e.uid)

def Separate (f : File) :=
  f.request.uid ≠ f.act.uid ∧
  (∀ z, f.file.terms=some z → z.uid≠f.act.uid ∧ z.uid≠f.request.uid) ∧
  (∀ e ∈ records f, f.request.uid≠e.uid ∧ f.act.uid≠e.uid ∧ ∀ z, f.file.terms=some z → z.uid≠e.uid)

theorem identity_iff (f) : identity f=true ↔ Separate f := by
  cases h : f.file.terms <;> simp [identity,Separate,isolated,h,Option.all,List.all_eq_true,and_assoc]

def ready (v : Applies) (f : File) (atTime cut : Moment) :=
  principal (debt f) && atIssue .exactAmount f.file f.act.time == some (debt f) &&
  f.file.issue.time.earlier f.act.time && identity f && Trace.ordered (records f) &&
  f.paid.all (fun e => (debt f).direct e && e.time.earlier atTime &&
    e.time != f.act.time && e.time != f.request.time) &&
  directed (debt f) f.request && f.act.deal==f.request.deal &&
  f.act.what.debt==f.request.what.key && f.act.time.earlier f.request.time &&
  cause v f.loan f.act.what.circumstance && !f.loan.contractExcludes &&
  f.request.time.through atTime && atTime.earlier f.loan.due && atTime.through cut

def Conditions (v : Applies) (f : File) (atTime cut : Moment) :=
  Principal (debt f) ∧ Origin .exactAmount f.file f.act.time (debt f) ∧
  f.file.issue.time.earlier f.act.time=true ∧ Separate f ∧ Trace.Admissible (records f) ∧
  (∀ e ∈ f.paid, Qualifies (debt f) e ∧ e.time.earlier atTime=true ∧
    e.time≠f.act.time ∧ e.time≠f.request.time) ∧
  Directed (debt f) f.request ∧ f.act.deal=f.request.deal ∧ f.act.what.debt=f.request.what.key ∧
  f.act.time.earlier f.request.time=true ∧ cause v f.loan f.act.what.circumstance=true ∧
  f.loan.contractExcludes=false ∧ f.request.time.through atTime=true ∧
  atTime.earlier f.loan.due=true ∧ atTime.through cut=true

theorem ready_iff (v f u t) : ready v f u t=true ↔ Conditions v f u t := by
  simp [ready,Conditions,principal_iff,origin_iff,identity_iff,Trace.ordered_iff,
    List.all_eq_true,direct_iff,directed_iff,and_assoc]

theorem atDemand (f u t) (ok : Conditions .both f u t) :
    earlier f.loan f.request f.act t=true := by
  obtain ⟨p,_,_,ids,_,_,who,d,k,g,z,no,s,n,a⟩ := ok
  rw [atCall]
  refine ⟨relevant _ _ z p no,who,?_,?_,ids.1,d,k,by rw [← strict]; exact z,g⟩
  all_goals simp only [Moment.through_iff,Moment.before_iff] at s n a ⊢; omega

end Dogma.Accelerate.LoanDemand
