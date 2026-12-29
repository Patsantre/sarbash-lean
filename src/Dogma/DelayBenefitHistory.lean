import Dogma.DelayBenefit



set_option autoImplicit false
namespace Dogma.Personal.Transfer.HistoryBenefits.Delay

abbrev Earlier := List (Item Delivery)
def history (h : Wire) (xs : Earlier) :=
  let b := h.debt.principal
  b.basis==.agreement && h.debt.component==.principal &&
    Trace.ordered (xs++[h.receipt]) &&
    xs.all (fun x => h.debt.file.born.through x.time &&
      x.time.earlier h.demand && b.direct x) &&
    volume b h.demand xs+h.debt.due==b.units

def History (h : Wire) (xs : Earlier) :=
  let b := h.debt.principal
  b.basis=.agreement ∧ h.debt.component=.principal ∧
    Trace.Admissible (xs++[h.receipt]) ∧
    (∀ x ∈ xs, h.debt.file.born.through x.time=true ∧
      x.time.earlier h.demand=true ∧ Qualifies b x) ∧
    ∃ n, Received b h.demand xs n ∧ n+h.debt.due=b.units

theorem history_iff (h xs) : history h xs=true ↔ History h xs := by
  simp [history,History,Trace.ordered_iff,List.all_eq_true,direct_iff,←received_iff,and_assoc]

def take (h : Wire) (xs : Earlier) (m : Material) : Option (Routes.Tape.Balance × Share) :=
  if history h xs then do
    let w ← check h
    let z ← Collateral.titleOf (book h w)
    let a ← select h.debt.principal m
    pure (w,⟨z,a⟩)
  else none

def Taken (h : Wire) (xs : Earlier) (m : Material) (w : Routes.Tape.Balance) (s : Share) :=
  History h xs ∧
  (h.debt.component=.principal ∧ Single.ordered h.debt h.terms h.receipt h.cut=true ∧
    Routes.Tape.go h.cover h.debt h.demand h.cut [Single.post h.receipt]=some w) ∧
  Shift (book h w) s.right ∧ Applies h.debt.principal m s.delay

theorem take_iff (h xs m w s) : take h xs m=some (w,s) ↔ Taken h xs m w s := by
  cases s
  unfold Taken
  rw [← history_iff,← check_iff,← shift_iff,← select_iff]
  simp [take,Defects.if_result,Option.bind_eq_some]
  intro _
  constructor
  · rintro ⟨_,a,_,b,_,c,rfl,rfl,rfl⟩
    exact ⟨a,b,c⟩
  rintro ⟨a,b,c⟩
  exact ⟨_,a,_,b,_,c,rfl,rfl,rfl⟩

theorem exactBalance {h xs m w s} (ok : take h xs m=some (w,s)) :
    volume h.debt.principal h.demand xs+s.right.held+s.right.successor.units =
      h.debt.principal.units ∧
    s.right.successor.creditor=h.cover.guaranty.surety ∧
    s.right.successor.debtor=h.debt.principal.debtor ∧
    s.right.date=h.receipt.time ∧ s.right.terms=h.terms := by
  obtain ⟨⟨_,_,_,_,n,t,b⟩,_,⟨_,_,_,sum,next,terms,date⟩,_⟩ := (take_iff ..).mp ok
  have vol := (received_iff ..).mpr t
  change s.right.held+(book h w).payment.paid.attributed=h.debt.due at sum
  rw [next]
  refine ⟨?_,rfl,rfl,date,terms⟩
  change volume h.debt.principal h.demand xs+s.right.held+
    (book h w).payment.paid.attributed=h.debt.principal.units
  omega

theorem agrees {h xs m w s} (prior : history h xs=true)
    (a : fromWire h m=some (w,s)) : take h xs m=some (w,s) := by
  have t : check h=some w ∧ acquire (book h w) m=some s := by
    simpa [fromWire,Option.bind_eq_some] using a
  obtain ⟨c,q,z⟩ := (acquire_iff ..).mp t.2
  obtain ⟨_,eq,_⟩ := c
  have same : h.debt.principal=(book h w).payment.primary.b := eq
  refine (take_iff ..).mpr ⟨(history_iff ..).mp prior,(check_iff ..).mp t.1,q,?_⟩
  rw [same]
  exact (select_iff ..).mp (keeps _ _ _ ((read_iff ..).mpr z))

end Dogma.Personal.Transfer.HistoryBenefits.Delay
