import Dogma.BatchSeller
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Exchange.Batch

def openAtNotice (o : Order) (xs : Entries) (h : Hold) (x : Item Delivery) :=
  let b := unpaid o.lot xs x
  {b with units:=b.units - (if h.delivery.time.earlier x.time then h.amount else 0)}



def completeEntry (o : Order) (xs : Entries) (h : Hold) (x : Item Delivery) :=
  let b := openAtNotice o xs h x
  o.cash.direct x || Instalments.mustTake (policy o) b x ||
    (decide (x.uid ∈ o.voluntaryPieces) && Instalments.inside ((policy o).forDebt b) x)

theorem complete_iff (o xs h x) : completeEntry o xs h x=true ↔
    Qualifies o.cash x ∨
    (let b := openAtNotice o xs h x
     Instalments.Due (policy o) b x ∨
       x.uid ∈ o.voluntaryPieces ∧ Instalments.Divisible ((policy o).forDebt b) x) := by
  simp [completeEntry,direct_iff,Instalments.must_iff,Instalments.inside_iff,or_assoc]

theorem noBackdating (o xs h x) (a : h.delivery.time.earlier x.time=false) :
    completeEntry o xs h x=atEntry o xs x := by
  simp [completeEntry,openAtNotice,a,atEntry]

theorem lastPiece (o xs h x k) (a : h.delivery.time.earlier x.time=true)
    (b : Qualifies o.lot x) (g : Received o.lot x.time (prior xs x) k)
    (l : k+h.amount+x.what.units=o.lot.units) : completeEntry o xs h x=true := by
  apply (complete_iff ..).mpr
  refine Or.inr (Or.inl (Or.inl (And.intro ?_ ?_)))
  · rw [←direct_iff] at b ⊢;exact b
  simp [openAtNotice,unpaid,a,(received_iff ..).mpr g];omega

def laterEntries (o : Order) (xs : Entries) (t : Moment) (h : Hold) :=
  Trace.ordered (seen xs t) && (seen xs t).all (completeEntry o xs h) &&
    withinDay o xs t && decide (volume o.cash t xs≤o.cash.units)

def AfterNotice (o : Order) (xs : Entries) (t : Moment) (h : Hold) :=
  Trace.Admissible (seen xs t) ∧
    (∀ x ∈ xs, x.time.through t=true → completeEntry o xs h x=true) ∧
    Daily o xs t ∧ volume o.cash t xs≤o.cash.units

theorem later_iff (o xs t h) : laterEntries o xs t h=true ↔ AfterNotice o xs t h := by
  simp [laterEntries,AfterNotice,Trace.ordered_iff,seen,List.all_eq_true,List.mem_filter,
    calendar_iff,and_imp,and_assoc]

def acceptedTotals (o : Order) (xs : Entries) (t : Moment) : Totals :=
  ⟨volume o.lot t xs,volume o.cash t xs⟩

def reconciled (o : Order) (xs : Entries) (t : Moment) (h : Hold) : Option Remainder := do
  let before ← totals o xs h.delivery.time
  let n ← exitLimit o before h.delivery.time
  let z := acceptedTotals o xs t
  if distinctNotice xs t h && directed o.lot h.delivery t && laterEntries o xs t h &&
      decide (0<h.amount ∧ h.amount≤n ∧ z.taken+h.amount≤o.lot.units) then
    some (bookSale o z h.amount)
  else none

theorem reconcile_iff (o xs t h w) :
    reconciled o xs t h=some w ↔
    ∃ before, totals o xs h.delivery.time=some before ∧
      ∃ n, exitLimit o before h.delivery.time=some n ∧
        distinctNotice xs t h=true ∧ directed o.lot h.delivery t=true ∧ AfterNotice o xs t h ∧
        0<h.amount ∧ h.amount≤n ∧ volume o.lot t xs+h.amount≤o.lot.units ∧
        bookSale o (acceptedTotals o xs t) h.amount=w := by
  simp [reconciled,bind,Option.bind_eq_some,later_iff,acceptedTotals,and_assoc]

theorem balancesAfter (o xs t h w) (p : reconciled o xs t h=some w) :
    w.released=h.amount ∧ 0<w.released ∧ w.supplied=volume o.lot t xs ∧
      w.supplied+w.stillDue+w.released=o.lot.units ∧
      (volume o.cash t xs=(o.lot.units-w.released)*o.unitPrice+w.surplus ∨ w.surplus=0) := by
  obtain ⟨_,_,_,_,_,_,_,q,_,b,rfl⟩ := (reconcile_iff ..).mp p
  exact ⟨rfl,q,rfl,by simp [bookSale,acceptedTotals];omega,by simp only [bookSale,acceptedTotals];omega⟩

theorem agreesIfBoth (o xs t h w z) (k : ceased o xs t h=some w) (p : reconciled o xs t h=some z) :
    w=z := by
  obtain ⟨_,_,_,_,d,m,_,_,_,_,_,rfl⟩ := (notice_iff ..).mp k
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := (reconcile_iff ..).mp p
  obtain ⟨_,a,b⟩ := (totals_iff ..).mp m
  unfold acceptedTotals
  rw [(received_iff ..).mpr a,(received_iff ..).mpr b]





def remainingClaim (o : Order) (xs : Entries) (t : Moment) (h : Hold) (n : Nat) := do
  let w ← reconciled o xs t h
  if EventKeys.distinct (trialKeys xs {} none t) then
    let j := decideClaim .accepted o {} xs (acceptedTotals o xs t) t {} (goodsClaim o n) 0
    if n≤w.stillDue then some (w,j) else some (w,Answer.amount)
  else none

theorem limited (o xs t h n w) :
    remainingClaim o xs t h n=some (w,.pass) ↔
    reconciled o xs t h=some w ∧ EventKeys.Unique (trialKeys xs {} none t) ∧ n≤w.stillDue ∧
      decideClaim .accepted o {} xs (acceptedTotals o xs t) t {} (goodsClaim o n) 0=.pass := by
  rw [← EventKeys.distinct_iff]
  unfold remainingClaim
  simp only [bind,Option.bind_eq_some]
  cases EventKeys.distinct (trialKeys xs {} none t) <;> simp
  constructor
  · rintro ⟨q,k,j⟩
    split at j
    · next p => obtain ⟨rfl,b⟩ := Prod.mk.inj (Option.some.inj j);exact ⟨k,p,b⟩
    cases j
  rintro ⟨k,p,b⟩
  exact ⟨w,k,by simp [p,b]⟩

theorem adjusted (o xs t h n w) :
    remainingClaim o xs t h n=some (w,.pass) ↔
    reconciled o xs t h=some w ∧ EventKeys.Unique (trialKeys xs {} none t) ∧
    0<n ∧ o.due.earlier t=true ∧ 0<volume o.cash t xs ∧
    (o.awaitWhole=false ∨ volume o.cash t xs=o.cash.units) ∧
    w.supplied+n+w.released ≤ o.lot.units ∧
    (w.supplied+n)*o.unitPrice ≤ volume o.cash t xs := by
  rw [limited]
  apply and_congr_right
  intro k
  obtain ⟨_,_,_,m,_⟩ := (reconcile_iff ..).mp k
  have advance := ((exit_iff ..).mp m).1
  obtain ⟨_,_,supplied,all,_⟩ := balancesAfter _ _ _ _ _ k
  rw [pass_iff]
  have law := (author_rule o xs (acceptedTotals o xs t) t {} n).2
  simp only [Passes,goodsClaim,sued,basedOnAcceptance,payFirst _ _ _ advance,
    law,true_and,Nat.add_zero,and_assoc]
  simp only [acceptedTotals,← supplied]
  constructor
  · rintro ⟨i,b,n,j,l,s,_,p⟩; exact ⟨i,n,j,l,s,by omega,p⟩
  rintro ⟨i,n,j,l,s,b,p⟩; exact ⟨i,by omega,n,j,l,s,by omega,p⟩

theorem noReturn (o xs t h n w) (a : remainingClaim o xs t h n=some (w,.pass)) :
    w.supplied+n+h.amount≤o.lot.units ∧ n<o.lot.units := by
  have k := (adjusted ..).mp a
  obtain ⟨p,q,_⟩ := balancesAfter _ _ _ _ _ k.1
  have j := k.2.2.2.2.2.2.1
  exact ⟨by rw [←p];exact j,by omega⟩

namespace Trials
def askAfter (xs : Entries) (qty n : Nat) :=
  (remainingClaim pre xs cut (stand qty) n).map Prod.snd

theorem later :
    demandLot pre laterCash 100=some .pass ∧
    askAfter laterCash 60 100=some .amount ∧
    askAfter laterCash 60 41=some .amount ∧
    askAfter laterCash 60 40=some .pass ∧
    askAfter afterCash 60 30=some .pass ∧
    askAfter afterCash 60 31=some .amount ∧
    askAfter (record 0 40) 20 40=some .pass ∧
    askAfter (record 0 40) 20 41=some .insufficient ∧
    askAfter laterCash 20 80=some .pass ∧
    askAfter laterCash 20 81=some .amount ∧
    askAfter laterCash 61 39=none ∧
    remainingClaim pre laterCash ⟨1,8⟩ (stand 60) 40=none := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Exchange.Batch
