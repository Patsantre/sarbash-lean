import Dogma.EndLawReach
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.EndConsequences.Reach
open EndScope



structure Line where
  part : Part
  price : Bond
  deriving Repr, DecidableEq

structure Record where
  pact : Agreement
  cut : Moment
  history : List Payment
  register : List Line
  law : Library
  deriving Repr, DecidableEq

def file (d : Record) (t : Line) : File :=
  ⟨t.part,d.pact,d.cut,t.part.debt,t.part.units,t.price,d.history⟩

def nearby (t u : Line) :=
  u.price.key == t.price.key || u.part.debt.bond.key == t.part.debt.bond.key

def certified (d : Record) (t : Line) :=
  decide (d.register.filter (nearby t) = [t])

def Listed (d : Record) (t : Line) :=
  d.register.filter (nearby t) = [t]

theorem listed_iff (d t) : certified d t=true ↔ Listed d t := by
  simp [certified,Listed]

theorem listed {d t} (h : Listed d t) : t ∈ d.register := by
  have m : t ∈ d.register.filter (nearby t) := by rw [h]; exact .head _
  exact (List.mem_filter.mp m).1

theorem identity {d t u} (h : Listed d t) (m : u ∈ d.register)
    (eq : u.price.key=t.price.key ∨ u.part.debt.bond.key=t.part.debt.bond.key) :
    u=t := by
  have e : nearby t u=true := by simpa [nearby] using eq
  have k := List.mem_filter.mpr ⟨m,e⟩
  rw [show d.register.filter (nearby t)=[t] from h] at k
  simpa using k

def applyTo (d : Record) (t : Line) :=
  if certified d t then evaluate (file d t) (inquiry (file d t) d.law) else none

def ReceivedFor (d : Record) (t : Line) (z : Result) :=
  Listed d t ∧ Established (file d t) (inquiry (file d t) d.law) z

theorem apply_iff (d t z) : applyTo d t=some z ↔ ReceivedFor d t z := by
  simp only [applyTo,ReceivedFor,←listed_iff,←evaluate_iff]
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

theorem ruleSource {d t z} (ok : applyTo d t=some z) (k n x) :
    .rule k n ∈ z.report.reasons x ↔
    ∃ s, (s,Rule.mk k n x) ∈ d.law.laws ∧ Applies (file d t) s := by
  obtain ⟨_,_,_,_,w,_,hw⟩ := (apply_iff ..).mp ok
  rw [←hw,reasons]; rfl

theorem scopeStatus {d t z} (ok : applyTo d t=some z) (k : Channel) :
    (k ∈ z.report.absent ↔ Checked (file d t) d.law k ∧
      ∀ r, Present (file d t) d.law r → r.channel≠k) ∧
    (.coverage k ∈ z.report.ask ↔ ¬ Checked (file d t) d.law k) := by
  obtain ⟨_,_,_,_,w,_,hw⟩ := (apply_iff ..).mp ok
  rw [←hw]; exact ⟨omitted .., incomplete ..⟩

theorem possible {d t z} (ok : applyTo d t=some z) (x ss qs) :
    Answer.mk x ss qs ∈ z.alternatives ↔
    ∃ w, Sole d.pact t.part w ∧ Consistent (file d t) d.law w x ∧
      support (inquiry (file d t) d.law) w x=ss ∧
      questions (inquiry (file d t) d.law) w=qs := by
  obtain ⟨_,h⟩ := (apply_iff ..).mp ok
  rw [alternatives_iff _ _ _ ((evaluate_iff ..).mpr h)]
  simp only [Permitted,rule_iff]; rfl

theorem noAnswer {d t z} (ok : applyTo d t=some z) :
    z.report.answers=[] ↔ ∃ w, Sole d.pact t.part w ∧
      (∃ p, Why (file d t) d.law w true p) ∧ ∃ q, Why (file d t) d.law w false q := by
  obtain ⟨_,_,_,_,w,g,e⟩ := (apply_iff ..).mp ok
  rw [←e,conflict_iff]
  have eq (x s) : Cites (inquiry (file d t) d.law) w x s ↔ Why (file d t) d.law w x s :=
    (reasons_iff ..).symm.trans (reasons ..)
  simp only [eq]
  constructor
  · exact fun v => ⟨w,g,v⟩
  · rintro ⟨w',g',v⟩
    have : w=w' := by unfold Sole at g g'; simpa [file] using g.symm.trans g'
    subst w'; exact v

theorem recorded {d t z} (h : applyTo d t=some z) (e) :
    e ∈ z.payments ↔ PriorPayment (file d t) e := by
  obtain ⟨_,_,_,r,_⟩ := (apply_iff ..).mp h
  rw [r,entries_iff]

theorem separate {d t u z y a b} (h : applyTo d t=some z) (g : applyTo d u=some y)
    (m : a ∈ z.payments) (n : b ∈ y.payments) (id : a.uid=b.uid) :
    a=b ∧ t=u ∧ z=y := by
  obtain ⟨ht,_,p,_⟩ := (apply_iff ..).mp h
  have hu := ((apply_iff ..).mp g).1
  obtain ⟨ma,_,_,i,_⟩ := (recorded h _).mp m
  obtain ⟨mb,_,_,j,_⟩ := (recorded g _).mp n
  have r := Trace.unique_id p.1 ma mb id
  subst b
  have eq : t=u := identity hu (listed ht) (.inl (i.symm.trans j))
  subst u
  exact ⟨rfl,rfl,Option.some.inj (h.symm.trans g)⟩


def pair (d : Record) (t u : Line) : Option (Result × Result) := do
  if t=u then none else
    let z ← applyTo d t
    let y ← applyTo d u
    return (z,y)

theorem pair_iff (d t u z y) : pair d t u=some (z,y) ↔
    t≠u ∧ ReceivedFor d t z ∧ ReceivedFor d u y := by
  by_cases h : t=u <;> simp [pair,h,bind,Option.bind_eq_some,←apply_iff]

theorem noShared {d t u z y} (h : pair d t u=some (z,y)) :
    ∀ a ∈ z.payments, ∀ b ∈ y.payments, a.uid≠b.uid := by
  obtain ⟨n,x,w⟩ := (pair_iff ..).mp h
  intro a m b r e
  exact n (separate ((apply_iff ..).mpr x) ((apply_iff ..).mpr w) m r e).2.1

end Dogma.EndConsequences.Reach
