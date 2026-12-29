import Dogma.FilingNominal

set_option autoImplicit false
namespace Dogma.Optional.Filing.Nominal
open Alternative Time Demand




structure Finding where
  optionHolder : Person
  start : Option Verdict
  duty : Verdict
  receivedPart : Bool
  balance : Account
  main : Option Reply
  deriving Repr, DecidableEq

def check (r : Rule) (f : File) (s : Step) : Option Finding :=
  if fit f then some ⟨f.i.z.authorized,canStart r f s,due r f,received f,account f,
    (evaluate r f).bind Report.principal⟩ else none

theorem check_iff (r f s y) : check r f s=some y ↔ Eligible f ∧
    y=⟨f.i.a.d,canStart r f s,due r f,received f,account f,(evaluate r f).bind Report.principal⟩ := by
  by_cases v : Eligible f
  · have e := ((optional_iff ..).mp v.1.1).2.2.2.2.1
    rw [check,if_pos ((fit_iff ..).mpr v),Option.some.injEq,and_iff_right v,e]
    exact eq_comm
  · simp [check,fit_iff,v]

theorem obligation {r f s y b} (ok : check r f s=some y) (k : f.i.h.tender=some b) :
    (y.duty=.yes ↔ Meets f b ∧ Window r f.i b.start) ∧
    (y.receivedPart=true ↔ Countable f b ∧ Taken f b) ∧
    (y.start=some .yes ↔ s=b.start ∧ Directed f.i s ∧ Window r f.i s) ∧
    (y.duty=.yes → hasChoice f b.start.what.actor=some true ∧
      b.start.what.actor≠f.i.a.k ∧ menu f.i.t f.i.x f.i.z.backup=some false) := by
  obtain ⟨v,rfl⟩ := (check_iff ..).mp ok
  have l : Room f s ↔ s=b.start := by simp [Room,k]
  refine ⟨due_iff _ _ _ k,Filing.received_iff _ _ k,?_,?_⟩
  · simp [start_iff,v,l]
  · intro d
    obtain ⟨m,w⟩ := (due_iff _ _ _ k).mp d
    obtain ⟨a,b,_,g⟩ := debtorOnly ((start_iff r f b.start).mpr
      ⟨v,by simp [Room,k],m.1.1,w⟩)
    exact ⟨a,b,g⟩

theorem preserve {r f y} (h : evaluate r f=some y) (s) :
    check r f s=some ⟨f.i.z.authorized,mayPropose r f s,y.mustAccept,y.received,
      y.balance,y.principal⟩ := by
  have ok := (evaluate_iff ..).mp h
  have m := (fit_iff ..).mpr (inclusion ok.1)
  have v := (status_iff ..).mpr ok.1
  obtain ⟨_,rfl⟩ := ok
  simp [check,m,h,report,canStart,mayPropose,v,Option.bind]

theorem afterPart {r f s y b} (ok : check r f s=some y) (k : f.i.h.tender=some b)
    (receivedNow : y.receivedPart=true) (n : b.offer.what.units < f.i.z.backup.units) :
    y.balance.credited=b.offer.what.units ∧
    y.balance.openAmount+b.offer.what.units=f.i.z.backup.units ∧
    0<y.balance.openAmount ∧ y.balance.extra=0 ∧
    y.main=none ∧ (∀ r' s' z, check r' f s'=some z → z.main=none) := by
  obtain ⟨_,rfl⟩ := (check_iff ..).mp ok
  change received f=true at receivedNow
  obtain ⟨q,i,j⟩ := remaining f b k receivedNow
  have noMain (u : Rule) : (evaluate u f).bind Report.principal=none := by
    cases e : evaluate u f with
    | none => rfl
    | some z =>
      have got : z.received=true := by
        rw [←((evaluate_iff ..).mp e).2]
        exact receivedNow
      exact (partial_receipt _ _ _ _ k e n got).2.2.1
  refine ⟨q,i,?_,j,noMain r,?_⟩
  · change 0 < (account f).openAmount
    omega
  · intro u w z h
    rw [((check_iff ..).mp h).2]
    exact noMain u

theorem gap {r f s y} (new : check r f s=some y) (old : evaluate r f=none) :
    ∃ b, f.i.h.tender=some b ∧ Countable f b ∧ Taken f b ∧
      y.balance.credited=b.offer.what.units ∧ 0<y.balance.openAmount ∧ y.main=none := by
  have a := (fit_iff ..).mpr ((check_iff ..).mp new).1
  have w : status f≠.ready := by intro j; simp [evaluate,j] at old
  obtain ⟨b,k,l,g,n⟩ := ((change f).mp ⟨a,w⟩).2.2
  have yes := ((obligation new k).2.1).mpr ⟨l,g⟩
  obtain ⟨credited,_,pos,_,none,_⟩ := afterPart new k yes n
  exact ⟨b,k,l,g,credited,pos,none⟩

end Dogma.Optional.Filing.Nominal
