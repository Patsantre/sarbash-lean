import Dogma.OlderCharge
set_option autoImplicit false
namespace Dogma.Cession.MovedAccrual.OlderCharge
open DueInterest

private theorem through {a b : Moment} (h : a.earlier b = true) : a.through b = true := by
  simp only [Moment.before_iff,Moment.through_iff] at h ⊢
  omega

private theorem parties {v x h t z} (k : DueInterest.Valid v x h t z) :
    Matches x.file.original x.file.move := by
  rcases k with ⟨_,_,_,a,j,_,_⟩|⟨_,y⟩
  · obtain ⟨_,only,u,r,e,_⟩ := j.2.1
    have same := InterestShare.sameRightAfter _ _ _ _ ((Mail.checked ..).mp r).2
      (fun y m => only y (List.mem_filter.mp m).1)
    have mt := e.2.2.1
    rw [same] at mt
    exact mt
  exact y.parties

private theorem add (m : Move) (as bs : List Bundle.Satellite) :
    Bundle.attached .together m (as ++ bs) =
      Bundle.attached .together m as ++ Bundle.attached .together m bs := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    unfold Bundle.attached at ih ⊢
    cases e : Bundle.present m a && Bundle.take .together a.term <;>
      simp [List.filter,e,ih]


theorem distinct {v x h s z} (a : Supported v x h s z) :
    z.details.transfer.sanction.units = 0 ∧
    z.balance.credited + z.balance.openAmount = z.details.period.sanction.units ∧
    z.balance.credited + z.balance.extra = paidIn x z.details s ∧
    (0 < z.balance.openAmount ↔ paidIn x z.details s < z.details.period.sanction.units) := by
  obtain ⟨_,_,_,_,no,_⟩ := a.2.1
  obtain ⟨m,k,p⟩ := a.2.2.1
  exact ⟨no,m,k,by omega⟩

def addition (x : Loan) (s : Statement) (n : Nat) :=
  if 0 < n ∧ Bundle.take .together x.liability = true
  then [toBuyer x (line x s n)] else []

theorem further {v x h s z} (a : Supported v x h s z) :
    z.allRights = z.details.companions ++ addition x s z.balance.openAmount := by
  obtain ⟨_,_,aa⟩ := a.1.2.2
  obtain ⟨_,_,w⟩ := (Bundle.checked_iff ..).mp aa
  obtain ⟨_,_,_,_,_,orig⟩ := (Bundle.whole_iff ..).mp w
  obtain ⟨_,_,all⟩ := a.2.2.2
  obtain ⟨_,_,g⟩ := (Bundle.checked_iff ..).mp all
  obtain ⟨_,_,_,_,_,fresh⟩ := (Bundle.whole_iff ..).mp g
  have edge := a.2.1.2.2.1
  obtain ⟨d,k,_,o,_⟩ := parties a.1.1
  have ok (n) : Bundle.present x.file.move (line x s n) = true :=
    (Bundle.present_iff ..).mpr ⟨d,k,o,through edge,by simp [line,link],rfl⟩
  rw [←fresh,←orig,append,add]
  change _ ++ Bundle.attached .together x.file.move _ = _ ++ _
  congr 1
  by_cases pos : 0 < z.balance.openAmount
  · cases tr : Bundle.take .together x.liability <;>
      simp [pos,addition,Bundle.attached,ok,List.filter,show (line x s z.balance.openAmount).term =
        x.liability from rfl,tr,toBuyer]
  simp [pos,addition,Bundle.attached]

theorem criterion {v x h s z} (a : Supported v x h s z) :
    z.allRights ≠ z.details.companions ↔
      paidIn x z.details s < z.details.period.sanction.units ∧
      Bundle.Default .together x.liability := by
  rw [←(distinct a).2.2.2,←Bundle.take_iff,further a,addition]
  split
  · next e =>
    refine iff_of_true ?_ e
    intro b
    have k := congrArg List.length b
    simp at k
    omega
  next e => simp [e]

theorem lengthBound {v x h s z} (a : Supported v x h s z) :
    z.allRights.length ≤ z.details.companions.length + 1 := by
  rw [further a,addition]
  split <;> simp <;> omega

end Dogma.Cession.MovedAccrual.OlderCharge
