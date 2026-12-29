import Dogma.SharedPetitionFile
import Dogma.WorkCause



set_option autoImplicit false
namespace Dogma.Forfeit.SharedPetition.Contract
open Redress Court.Work
open Redress.Fault.Trials (day)
open Shared.Division.Basis (Reading)

structure Record where
  terms : Covenant
  job : Case
  count : Nat
  date : Nat
  ownCause : Bool
  customerGrade : Option (Moment × Fault.Degree)




def history (w : Record) : History :=
  let h := claim w.job true 100
  match w.customerGrade with
  | none => h
  | some g =>
    {h with day := fun i =>
      let d := h.day i
      if i = w.date then {d with file := {d.file with grade := some g}} else d}

def linked (w : Record) :=
  w.job.service == w.terms.service && w.job.price == w.terms.price &&
  w.terms.fine != w.job.service.key && sides w.job &&
  w.job.promised.earlier w.job.delivered && w.job.promised.earlier w.job.paid &&
  w.job.otherCause && decide (w.date ∈ daysOf w.job w.count)

def dossier (w : Record) : File :=
  let h := history w
  { history := h, choice := fun i => (h.day i).late, count := w.count
    docket := w.terms.docket, fine := w.terms.fine
    incident := ⟨w.job.price,day w.date,.missing⟩, noted := h.observe
    acts := ⟨w.ownCause,linked w,Evidence.ofOption (some w.job.contractorBlame),
      false,false,false,false,false⟩ }

def Connection (w : Record) :=
  w.job.service = w.terms.service ∧ w.job.price = w.terms.price ∧
  w.terms.fine ≠ w.job.service.key ∧ sides w.job = true ∧
  w.job.promised.earlier w.job.delivered = true ∧ w.job.promised.earlier w.job.paid = true ∧
  w.job.otherCause = true ∧ w.date ∈ daysOf w.job w.count

theorem work_iff (v w p) : mayAsk404 v (dossier w) p = true ↔
    p = w.job.price.debtor ∧ Scope v (dossier w) ∧ w.ownCause = true ∧
      Connection w ∧ w.job.contractorBlame = true := by
  have a : Contribution (dossier w) ↔
      w.ownCause = true ∧ Connection w ∧ w.job.contractorBlame = true := by
    cases h : w.job.contractorBlame <;>
      simp [Contribution,dossier,linked,Connection,Evidence.ofOption,h,and_assoc]
  rw [mayAsk404_iff,a]
  rfl

theorem retained (v w p) (h : mayAsk404 v (dossier w) p = true) :
    0 < w.date ∧ w.date ≤ w.count ∧ w.date ∈ w.job.sharedDays ∧
    Delay.lateDebt (calendar w.job true) 0 (day w.date) = true ∧
    ¬(obstructs w.job = true ∧ (start w.job).through (day w.date) = true ∧
      (day w.date).earlier w.job.delivered = true) := by
  obtain ⟨_,_,_,⟨_,_,_,_,_,_,_,m⟩,_⟩ := (work_iff ..).mp h
  obtain ⟨a,b,c,_,_,_,k,t⟩ := Court.Work.separate _ _ _ m
  exact ⟨a,b,c,k,t⟩



theorem roleOfRequest (v w p b) (h : mayAsk404 v (dossier w) p = true) (pos : 0 < b) :
    role w.job true w.count b = .must := by
  obtain ⟨_,_,_,⟨_,_,_,s,i,j,u,m⟩,c⟩ := (work_iff ..).mp h
  have paid := (days_iff ..).mp m
  have unit := ((time ..).mp paid.2.2.2.2).1
  have count : 0 < (daysOf w.job w.count).length := by
    cases k : daysOf w.job w.count <;> simp [k] at m ⊢
  exact (link ..).mpr ⟨rfl,i,j,u,s,Nat.mul_pos (Nat.mul_pos count unit) (by decide),pos,c⟩



def checkAmount (r : Reading) (w : Record) (left : Nat) :=
  let x := dossier w
  proposal r x w.job.price.debtor left &&
    daysOf w.job w.count == [w.date] &&
    (accrued x).any fun s => decide (s / 10000 - left ≤ room w.job w.count)

theorem amount_iff (v w a b) (net : accrued (dossier w) = some (b * 10000)) :
    checkAmount v w a = true ↔
    mayAsk404 v (dossier w) w.job.price.debtor = true ∧
      daysOf w.job w.count = [w.date] ∧ 0 < a ∧ a < b ∧ b - a ≤ room w.job w.count := by
  simp [checkAmount,proposal,net,Option.any,Shared.valid_iff,Shared.Valid]
  constructor
  · rintro ⟨⟨⟨h,_,p,q⟩,d⟩,l⟩
    exact ⟨h,d,p,q,l⟩
  rintro ⟨h,d,p,q,l⟩
  exact ⟨⟨⟨h,Nat.le_of_lt q,p,q⟩,d⟩,l⟩




theorem replay_iff (v w e g b a)
    (right404 : mayAsk404 v (dossier w) w.job.price.debtor = true)
    (one : daysOf w.job w.count = [w.date])
    (net : accrued (dossier w) = some (b * 10000))
    (gross : atRate w.job false 100 w.count = some (g * 10000))
    (old : atRate w.job true 100 w.count = some (b * 10000))
    (real : 0 < b) (bound : b ≤ g)
    (ok : heard w.terms w.job e w.count a = true) :
    checkAmount v w a = true ↔ ∃ z, hear w.terms w.job e w.count a a = some z := by
  have m := roleOfRequest _ _ _ _ right404 real
  rw [amount_iff v w a b net]
  simp only [heard_iff,ok,gross,old,Option.some.injEq,true_and,exists_eq_left']
  simp [Court.Work.exact,fileOf,Shared.Valid,one,right404,m,bound,and_assoc]
  omega

end Dogma.Forfeit.SharedPetition.Contract
