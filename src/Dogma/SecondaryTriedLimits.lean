import Dogma.SecondaryTried
set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.Presentation.Tried
open Offset

theorem stillEmpty {v a d i c r} (h : explain v a d i c=some r)
    (funds : a.bank.funds.amount=0) (other : r.second.canOffset=0)
    (notPaid : r.second.booked.cash+r.second.booked.net=0) (n) :
    r.second.maySeek.allows n=true ↔ min a.relation.bound r.second.refusedOrLate=n := by
  obtain ⟨_,_,p,_⟩ := (exactFile ..).mp h
  obtain ⟨_,j,u⟩ := (record ..).mp p
  obtain ⟨_,_,z,s,g,_,b⟩ := (found_iff _ _ _ _ j _ _).mp u
  rw [←b] at other notPaid ⊢
  simp only [report,observed] at other notPaid ⊢
  have k (left) : debit a.facts.principal.b a.bank d.time c.path.owns c.accessNow left=0 := by
    simp [debit,funds]
  rw [k,other,Register.used,notPaid]
  exact noMeans _ _ _ _ _ (eligible _ _ _ g).1

theorem offsetPossible {v a d i c r} (h : explain v a d i c=some r)
    (once : v.repeatRule=.once) (n) (pos : 0<n) :
    ∃ s, Quota.account v.quota v.law a d.time c.path=some s ∧
      (n≤r.second.canOffset ↔
        (∃ size b,Hearing.applyLimit v.law.hearing (trial v.law a.facts d.time size c.path)
          d.time (initial a.facts s)=some b ∧ b.net=n) ∧
        (Quota.applies v.quota a.facts c.path=true →
          n+s.offset a.facts.principal.b.key ≤ a.facts.ban.scope.above)) := by
  obtain ⟨_,_,p,_⟩ := (exactFile ..).mp h
  obtain ⟨_,j,u⟩ := (record ..).mp p
  obtain ⟨_,_,_,s,_,k,b⟩ := (found_iff _ _ _ _ j _ _).mp u
  refine ⟨s,k,?_⟩
  rw [←b]
  simp only [report,once]
  exact Quota.attainable _ _ _ _ _ _ n pos
end Dogma.Secondary.Means.Instant.Presentation.Tried
