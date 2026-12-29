import Dogma.SecondaryPrefix
set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.Presentation.Prefix

theorem admission (v a d full e) (ok : reviewAt v a d full=some (.assessed e)) :
    e.allows true=true ↔ ∃ c n, Permitted v (residual a) d.time c n ∧ d.what.amount≤n :=
  canSeek _ _ _ _ ((current ..).mp ok).2.2.2

theorem bookkeeping (v a d full e) (ok : reviewAt v a d full=some (.assessed e))
    (rows : List (Choice × Opinion)) (c : Choice) (r : Result)
    (u : consult v (residual a) d.time=some rows) (m : (c,.found r)∈rows) :
    (opening a).credited+r.booked.principalLeft+r.booked.cash+r.booked.net=a.relation.debt.units ∧
    (opening a).extra=0 ∧
    ∀ n,r.maySeek.allows n=true →
      n≤r.booked.principalLeft ∧ n≤r.refusedOrLate ∧ n≤a.relation.bound := by
  have k := ((current ..).mp ok).2.1
  obtain ⟨_,_,f,_,z⟩ := (opening_iff a (opening a)).mp rfl
  obtain ⟨p,_,_,_,s⟩ := intact _ _ _ _ u c r m
  change r.booked.principalLeft+(r.booked.cash+r.booked.net)=(opening a).openAmount at p
  exact ⟨by omega,by omega,s⟩

theorem claimBounds (v a d full e) (ok : reviewAt v a d full=some (.assessed e))
    (yes : e.allows true=true) :
    d.what.amount≤a.relation.bound ∧
    d.what.amount≤a.history.request.what.amount ∧
    ∃ c r rows, consult v (residual a) d.time=some rows ∧
      (c,.found r)∈rows ∧ (opening a).credited + d.what.amount +
        r.booked.cash + r.booked.net ≤ a.relation.debt.units := by
  have p := ((current ..).mp ok).2.2.2
  obtain ⟨b,n,h,l⟩ := limits _ _ _ _ p yes
  obtain ⟨u,_,_,_,_,_,_,_,_,_,_,_,k,z⟩ := h
  have le : n≤a.history.request.what.amount := by
    rw [←z]
    unfold schedule;split
    · exact Nat.le_refl _
    unfold denied
    cases r : (visibleHistory (residual a).history d.time).answer with
    | none => exact Nat.zero_le _
    | some s =>
      change (if s.what.received.any (fun t => t.earlier d.time) then s.what.refused else 0) ≤ _
      split
      · exact ((valid_iff ..).mp (k s r)).2.2.2.2.2.1
      exact Nat.zero_le _
  refine ⟨b,Nat.le_trans l le,?_⟩
  obtain ⟨c,y,q,j⟩ := (admission _ _ _ _ _ ok).mp yes
  obtain ⟨_,rows,i,_⟩ := (examine_iff ..).mp p
  obtain ⟨r,m,pay⟩ := (correspondence _ _ _ _ i c y).mpr q
  obtain ⟨eq,_,g⟩ := bookkeeping _ _ _ _ _ ok rows c r i m
  have len := (g _ pay).1
  exact ⟨c,r,rows,i,m,by omega⟩
end Dogma.Secondary.Means.Instant.Presentation.Prefix
