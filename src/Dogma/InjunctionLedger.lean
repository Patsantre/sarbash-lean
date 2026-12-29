import Dogma.InjunctionIncident
set_option autoImplicit false
namespace Dogma.Injury.Restraint.Decision.Incident

def losses (b : Book) (x : Case) (a : Sheet) :=
  (b.paid.filter fun p => p.time.through x.filed).filter fun p => a.loss.atTime.through p.time

def action (b : Book) (r : Need) (x : Case) (p : Evidence) :=
  if registered b b.current then decision r x b.current p else none

def collect (b : Book) (x : Case) (a : Sheet) : Option Account := do
  if indexed b a && proof x a && Trace.ordered (b.paid.filter fun p => p.time.through x.filed) then
    let d ← Redress.consequence (act a) x.filed a.loss true
    some (balance d x.filed (losses b x a))
  else none

def combined (b : Book) (r : Need) (x : Case) (p : Evidence) (a : Sheet) :=
  (action b r x p,collect b x a)

def Relief (b : Book) (r : Need) (x : Case) (p : Evidence) (o : Order) :=
  Present b b.current ∧ x.title.answer=x.claimed ∧ basis x b.current=.yes ∧
    p=.yes ∧ (r=.atFiling ∨ present x b.current x.heard=true) ∧ model x=o

theorem order_iff (b r x p o) : action b r x p=some o ↔ Relief b r x p o := by
  by_cases h : Present b b.current <;> simp [action,present_iff,h,grant,Relief]

def Recovery (b : Book) (x : Case) (a : Sheet) (z : Account) :=
  Filed b a ∧ Breach x a ∧ Trace.Admissible (b.paid.filter fun p => p.time.through x.filed) ∧
  Redress.Interest (act a) x.filed a.loss ∧ a.loss.id≠(act a).debt.key ∧
  ∃ n, Received (Redress.newDuty (act a) a.loss) x.filed (losses b x a) n ∧ Balances a.loss.units n z

theorem money_iff (b x a z) : collect b x a=some z ↔ Recovery b x a z := by
  simp only [collect,bind,Option.bind_eq_some]
  by_cases h : (indexed b a && proof x a && Trace.ordered
    (b.paid.filter fun p => p.time.through x.filed)) = true
  · rw [if_pos h]
    simp only [bind,Option.bind_eq_some,Redress.cause,Option.some.injEq,balance_iff]
    have k := h
    simp only [Bool.and_eq_true,indexed_iff,proof_iff,Trace.ordered_iff] at k
    constructor
    · rintro ⟨d,⟨p,_,n,rfl⟩,u⟩
      exact ⟨k.1.1,k.1.2,k.2,p,n,u⟩
    · rintro ⟨_,_,_,p,n,u⟩
      exact ⟨_,⟨p,True.intro,n,rfl⟩,u⟩
  · rw [if_neg h]
    simp only [Bool.and_eq_true,indexed_iff,proof_iff,Trace.ordered_iff] at h
    constructor
    · intro bad
      cases bad
    · intro k
      exact False.elim (h ⟨⟨k.1,k.2.1⟩,k.2.2.1⟩)

theorem both (b r x p a o z) : combined b r x p a=(some o,some z) ↔
    Relief b r x p o ∧ Recovery b x a z := by
  simp only [combined,Prod.mk.injEq,order_iff,money_iff]

theorem oneEpisode (b x y) (a d : Sheet) (u v) (k : a.loss.id=d.loss.id)
    (h : collect b x a=some u) (j : collect b y d=some v) : a=d :=
  oneLoss _ _ _ ((money_iff ..).mp h).1 ((money_iff ..).mp j).1 k

theorem onePayment (b x y a d u v) (h : collect b x a=some u) (j : collect b y d=some v)
    (p : Item Delivery) (l : (Redress.newDuty (act a) a.loss).direct p=true)
    (g : (Redress.newDuty (act d) d.loss).direct p=true) : a=d := by
  exact oneEpisode b x y a d u v (((direct_iff ..).mp l).2.1.symm.trans
    ((direct_iff ..).mp g).2.1) h j

theorem sameTitle (b r x p a o z) (h : combined b r x p a=(some o,some z)) :
    a.signal.belongs=o.title ∧ o.content=a.signal.about ∧
    (a.signal.key=b.current.key → a.signal=b.current) := by
  obtain ⟨g,m⟩ := (both ..).mp h
  obtain ⟨seen,_,_,_,_,rfl⟩ := g
  have s := m.2.1
  exact ⟨s.2.2.1,s.2.2.2.1,oneSignal b _ _ m.1.2.2 seen⟩

theorem noCashEffect (b r x p a ps) :
    (combined {b with paid:=ps} r x p a).1=(combined b r x p a).1 := rfl

end Dogma.Injury.Restraint.Decision.Incident
