import Dogma.AgencyCosts


set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.Postings
open Agency Agency.Posted Agency.Ledger

theorem paidFor (u v f xs x ys t b r) (h : (b,r)∈settle u v f xs x ys t) :
    (b,r.due)∈amounts u v f xs x ∧
    r.balance+r.applied=r.due ∧ r.applied+r.repeated=r.sent ∧
    (r.repeated=0 ↔ EventKeys.Unique (Pay.assigned (Pay.before ys t))) := by
  obtain ⟨w,a,j,rfl⟩ := (settlement ..).mp h
  exact ⟨(amounts_iff ..).mpr ⟨w.1,a,rfl⟩,Pay.accounts _ _ _ _ j⟩

theorem preserve (u v f xs x ys t b n)
    (h : (b,n)∈amounts u v f xs x) (w : Stable v f xs x ys t)
    (m : Pay.Journal u (scenario v f xs x) b (Pay.before ys t)) :
    ∃ r, (b,r)∈settle u v f xs x ys t ∧ r.due=n ∧ r.balance+r.applied=n := by
  obtain ⟨_,k,rfl⟩ := (amounts_iff ..).mp h
  exact ⟨_,(settlement ..).mpr ⟨w,k,m,rfl⟩,rfl,(Pay.accounts _ _ _ _ m).1⟩

theorem evidence (u v f xs x ys t b r) (h : (b,r)∈settle u v f xs x ys t) :
    total v f xs x.order.j.start=0 ∧ total v f xs x.asOf=0 ∧ total v f xs t=0 ∧
    (∀ e∈prior x.order.c x.asOf, e.uid ∉ numbers x [] x.asOf) ∧
    ∀ e∈prior x.order.c t, e.uid ∉ numbers x ys t := by
  have d := ((settlement ..).mp h).1
  have c := dates v f xs x d.1
  exact ⟨c.1,c.2,d.2.2.1,d.1.2.1,d.2.1⟩

theorem prevents (u v f xs x ys t) (bad :
    0<total v f xs x.order.j.start ∨ 0<total v f xs x.asOf ∨ 0<total v f xs t ∨
    (∃ e∈prior x.order.c t,e.uid∈numbers x ys t)) : settle u v f xs x ys t=[] := by
  have n : second v f xs x ys t≠none := by
    intro d
    have a := (second_iff ..).mp d
    have c := dates v f xs x a.1
    rcases bad with l|k|p|⟨e,m,g⟩
    · exact Nat.ne_of_gt l c.1
    · exact Nat.ne_of_gt k c.2
    · exact Nat.ne_of_gt p a.2.2.1
    · exact a.2.1 e m g
  exact if_neg n
end Dogma.Redress.Replacement.Repair.Postings
