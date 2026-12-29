import Dogma.ActiveRelation
set_option autoImplicit false
namespace Dogma.Plural.Active.Relation
structure Promise where
  given : Moment
  endAt : Moment
  binding : Evidence





def addStay (a : FileAt) (g : GroundOf Promise) : FileAt :=
  let s : Stay := ⟨g.creditors,g.content.given,g.content.endAt,g.content.binding==.yes,
    g.duty.key,g.duty.deal,g.debtor⟩
  if g.duty=a.debt.file then {a with extensions:=s::a.extensions} else a

def excused (a : FileAt) (e : Letter) (p : Promise) :=
  if p.given.through e.time && e.time.earlier p.endAt &&
    !a.accelerated.any (fun t => t.through e.time) then p.binding else Evidence.no

theorem separate (a : FileAt) (g : GroundOf Promise) (d p t)
    (k : p∉g.creditors) : late (addStay a g) d p t=late a d p t := by
  by_cases h : g.duty=a.debt.file
  · simp [late,addStay,defers,k,h]
    rfl
  simp [addStay,h]

theorem mismatch {a : FileAt} {g : GroundOf Promise} (h : g.duty ≠ a.debt.file) :
    addStay a g=a := by simp [addStay,h]

theorem independent (a : FileAt) (g : GroundOf Promise) (e : Letter) (d t)
    (k : e.what.creditor∉g.creditors) :
    live (addStay a g) d t e=live a d t e := by
  unfold live
  rw [separate a g _ _ _ k]
  unfold addStay
  simp only
  split <;> rfl

theorem preserved {a e r c} (h : weigh excused a e r c=some .excluded) (d t) :
    live (addStay a r.what.relation) d t e=live a d t e :=
  independent _ _ _ _ _ ((excluded ..).mp h).2.2

theorem extension (a : FileAt) (g : GroundOf Promise) (e : Letter)
    (m : e.what.creditor∈g.creditors) (d : g.duty=a.debt.file)
    (p : g.debtor=e.what.debtor) :
    late (addStay a g) e.what.debtor e.what.creditor e.time=true ↔
    excused a e g.content=.yes ∨ late a e.what.debtor e.what.creditor e.time=true := by
  cases x : g.content.given.through e.time <;> cases y : e.time.earlier g.content.endAt <;>
    cases z : a.accelerated.any (fun t => t.through e.time) <;>
    simp [late,addStay,defers,excused,m,d,p,x,y,z]

theorem allowed {a e r c v} (h : weigh excused a e r c=some (.assess v)) :
    late (addStay a r.what.relation) e.what.debtor e.what.creditor e.time=true ↔
    v=.yes ∨ late a e.what.debtor e.what.creditor e.time=true := by
  rw [judge] at h
  obtain ⟨g,m⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,t,k,d,_⟩ := (details ..).mp g
  simp at m
  obtain ⟨_,w,rfl⟩ := m
  exact extension a r.what.relation e w d (k.trans t)
end Dogma.Plural.Active.Relation
