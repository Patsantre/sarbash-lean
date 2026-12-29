import Dogma.FutureSumTransfer


set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace Dogma.Cession.Prospect.Named.General.Sums

theorem volumeSeen (x : Sale) (t : Moment) (ps : Live.Payments) :
    volume x.right.b t ((dated ps t).filter (addressed x)) = volume x.right.b t ps := by
  unfold dated
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have a : x.right.b.direct p=true → addressed x p=true := by
      intro h
      obtain ⟨m,n,_⟩ := (direct_iff ..).mp h
      simp [addressed,pair,ref,m,n]
    cases d : x.right.b.direct p <;> cases k : p.time.through t <;>
      cases c : addressed x p <;> simp_all [List.filter_cons,volume]

theorem amountAt (j x t) : basis j x t=balance x.right.b t j.cash := by
  simp [basis,wires,balance,volumeSeen]

theorem bothDates (w j x cut seen ok f n u)
    (h : run w j x cut seen ok f n=some u) (m : w.stage=.agreement) :
    x.born.earlier w.terms.agreed=true ∧ w.date=w.terms.agreed ∧
    w.date.through u.acquired.date=true ∧ u.acquired.date.through cut=true ∧
    cut.through seen=true := by
  obtain ⟨_,p,g⟩ := (run_iff ..).mp h
  obtain ⟨_,b,k,r,_⟩ := p
  obtain ⟨_,_,l,a,_⟩ := origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ g
  exact ⟨by simpa [compatible,m] using b,by simpa [compared,m] using r,k,l,a⟩

theorem reduction (w j x cut seen ok f n u i)
    (h : run w j x cut seen ok f n=some u) (q : w.wording.quantity=some i)
    (m : w.meaning=.outstanding) :
    let z := basis j x w.date
    let a := basis j x u.acquired.date
    i=z.openAmount ∧ z.credited≤a.credited ∧
    (a.credited-z.credited)+u.part.acquired.b.units+u.part.prior.b.units=i ∧
    u.part.acquired.b.units≤i := by
  have p := ((run_iff ..).mp h).2.1
  have d := p.2.2.1
  have value := quantity _ _ _ _ _ p _ q
  simp only [showAs,m,Live.remaining] at value
  have l := decreasing x.right.b j.cash _ _ d
  rw [←amountAt,←amountAt] at l
  have total (t : Moment) :
      (basis j x t).credited+(basis j x t).openAmount=x.right.b.units := by
    obtain ⟨_,_,r⟩ := (balance_iff x.right.b t (wires j x t) _).mp rfl
    exact r.1
  have earlier := total w.date
  have later := total u.acquired.date
  have tail := (allocated _ _ _ _ _ _ _ _ _ h).2.2.2.2.2.2
  dsimp only
  omega

theorem face (w j x cut seen ok f n u i)
    (h : run w j x cut seen ok f n=some u) (q : w.wording.quantity=some i)
    (m : w.meaning=.nominal) :
    i=x.right.b.units ∧
    (basis j x u.acquired.date).credited+u.part.prior.b.units+u.part.acquired.b.units=i := by
  have a := quantity _ _ _ _ _ ((run_iff ..).mp h).2.1 _ q
  simp [showAs,m] at a
  exact ⟨a,((allocated _ _ _ _ _ _ _ _ _ h).2.2.2.2.2.2).trans a.symm⟩
end Dogma.Cession.Prospect.Named.General.Sums
