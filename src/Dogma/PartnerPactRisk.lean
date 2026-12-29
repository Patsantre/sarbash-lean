import Dogma.PartnerPactAdmission
import Dogma.CessionOutsider
set_option autoImplicit false

namespace Dogma.Cession.Votes.PartnerPact

theorem live_iff (r m t c) (f : Facts) (b xs a) (live : Active m a) :
    evaluate (.oneOf a) r m t c {f with group := .joint xs none} b = some true ↔
    Creditors m xs ∧ Nominees m xs a.people ∧ Other r m t c f b ∧
      ∃ p ∈ a.people, Assent m f.approvals p := by
  simp [oneOf_iff,Result,Valid,Support,live,and_assoc]

def Alternative.only (a : Alternative) (p : Person) := {a with people := [p]}

theorem getD_iff (x : Option Bool) : x.getD false = true ↔ x = some true := by
  cases x <;> simp

theorem single_iff (r m t c) (f : Facts) (b xs a p) (live : Active m a) :
    allowed r m t c {f with group := .joint xs (some (a.only p).fixed)} b = true ↔
    Creditors m xs ∧ (p ∈ xs ∧ p ≠ m.old) ∧ Other r m t c f b ∧ Assent m f.approvals p := by
  rw [← fixed_eq r m t c f b xs (a.only p) (.inr ⟨p,rfl⟩),getD_iff,
      live_iff r m t c f b xs (a.only p) live]
  have d : Many.Distinct [p] := .cons (by simp) .nil
  simp [Nominees,Alternative.only,d]



theorem reduction (r m t c) (f : Facts) (b xs a) (live : Active m a) :
    evaluate (.oneOf a) r m t c {f with group := .joint xs none} b = some true ↔
    Nominees m xs a.people ∧ ∃ p ∈ a.people,
      allowed r m t c {f with group := .joint xs (some (a.only p).fixed)} b = true := by
  rw [live_iff r m t c f b xs a live]
  simp only [single_iff r m t c f b xs a _ live]
  constructor
  · rintro ⟨cr,n,h,p,i,s⟩
    exact ⟨n,p,i,cr,n.2.2 p i,h,s⟩
  · rintro ⟨n,p,i,cr,_,h,s⟩
    exact ⟨cr,n,h,p,i,s⟩




def Full (r : Right) (m : Move) (c : Bargain) :=
  r.b.conduct = .doAct ∧ r.b.units = c.quantity ∧ m.next ≠ m.debtor

def project (r : Right) (m : Move) (c : Bargain) (xs : List Person) (ok : Bool) :=
  if r.b.conduct = .doAct ∧ r.b.units = c.quantity ∧ m.next ≠ m.debtor ∧ ok = true
  then some (Outsider.file r (Outsider.replace m xs)) else none

theorem project_iff (r m c xs ok z) :
    project r m c xs ok = some z ↔
    Full r m c ∧ ok = true ∧ z = Outsider.file r (Outsider.replace m xs) := by
  unfold project
  split <;> simp_all [Full,and_assoc,eq_comm]

def transfer (r : Right) (m : Move) (c : Bargain) (sig : List Approval)
    (xs : List Person) (a : Alternative) :=
  project r m c xs ((evaluate (.oneOf a) r m m.date c
    {group := .joint xs none, approvals := sig} Trials.plain).getD false)

theorem transfer_iff (r m c sig xs a z) :
    transfer r m c sig xs a = some z ↔
    Full r m c ∧ Valid m xs a ∧ Other r m m.date c {approvals := sig} Trials.plain ∧
      Support m xs a sig ∧ z = Outsider.file r (Outsider.replace m xs) := by
  rw [transfer,project_iff,getD_iff]
  have h := oneOf_iff r m m.date c {approvals := sig} Trials.plain xs a (some true)
  simp only [Result,true_iff] at h
  rw [h]
  simp [and_assoc]

theorem transfer_fixed (r m c sig xs a) (h : ¬ Active m a ∨ ∃ p, a.people = [p]) :
    transfer r m c sig xs a = Outsider.substituteParty r m c sig xs (some a.fixed) := by
  rw [transfer,fixed_eq r m m.date c {approvals := sig} Trials.plain xs a h]
  rfl

theorem transfer_live (r m c sig xs a z) (live : Active m a) :
    transfer r m c sig xs a = some z ↔
      Nominees m xs a.people ∧ ∃ p ∈ a.people,
        Outsider.substituteParty r m c sig xs (some (a.only p).fixed) = some z := by
  rw [transfer,project_iff,getD_iff,reduction r m m.date c {approvals := sig} Trials.plain xs a live]
  constructor
  · rintro ⟨full,⟨n,p,i,h⟩,eq⟩
    exact ⟨n,p,i,(project_iff r m c xs
      (Outsider.supported r m c sig (.joint xs (some (a.only p).fixed))) z).mpr ⟨full,h,eq⟩⟩
  · rintro ⟨n,p,i,h⟩
    obtain ⟨full,q,eq⟩ := (project_iff r m c xs
      (Outsider.supported r m c sig (.joint xs (some (a.only p).fixed))) z).mp h
    exact ⟨full,⟨n,p,i,q⟩,eq⟩

theorem previous {r m c sig xs a z} (h : transfer r m c sig xs a = some z) :
    ∃ p, Outsider.substituteParty r m c sig xs (some p) = some z := by
  by_cases live : Active m a
  · obtain ⟨_,p,_,e⟩ := (transfer_live _ _ _ _ _ _ _ live).mp h
    exact ⟨_,e⟩
  rw [transfer_fixed _ _ _ _ _ _ (.inl live)] at h
  exact ⟨_,h⟩

open Plural.Active

theorem risk {r m c sig xs a z} (h : transfer r m c sig xs a = some z)
    {u v t q out} (e : Plural.Active.evaluate u v z q t = some out)
    (k) (i : k = m.next ∨ k ∈ xs ∧ k ≠ m.old) :
    Plural.Active.ceiling z.debt (debtor z) k = some r.b.units := by
  obtain ⟨_,old⟩ := previous h
  exact Outsider.risk old e k i

theorem paid {r m c sig xs a z} (h : transfer r m c sig xs a = some z)
    {u v t q} (e : Balance.check u v z q t m.next = some .closed) :
    ∀ p ∈ xs, p ≠ m.old → Balance.check u v z q t p = some .closed := by
  obtain ⟨_,old⟩ := previous h
  exact Outsider.paid old e

end Dogma.Cession.Votes.PartnerPact
