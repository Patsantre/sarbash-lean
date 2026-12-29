import Dogma.RiskSite



set_option autoImplicit false
namespace Dogma.Indemnify.Title.Site.Book
structure Record where
  principal : Bond
  subordinate : Bond
  verified : Evidence
  deriving DecidableEq, Repr
def accepts (r : Record) (k : Contract) :=
  r.verified==Evidence.yes && r.principal==k.main && r.subordinate==k.sub &&
  decide (0<k.main.units ∧ 0<k.sub.units)

def eligible (f : File) (e : Item Delivery) := e.what.object==Object.money f.terms.currency
def money (f : File) (es : List (Item Delivery)) := es.filter (eligible f)
def other (f : File) (es : List (Item Delivery)) := es.filter fun e => !eligible f e

theorem partition (f es e) :
    (e ∈ money f es ↔ e ∈ es ∧ e.what.object=.money f.terms.currency) ∧
    (e ∈ other f es ↔ e ∈ es ∧ e.what.object≠.money f.terms.currency) := by
  simp [money,other,eligible,List.mem_filter]

def statement (f a p w es) :=
  if Trace.ordered es then
    (Partial.run f a p w (money f es)).map fun v => (v.1,v.2,other f (seen w es))
  else none

theorem audit (f a p w es n z us) :
    statement f a p w es=some (n,z,us) ↔ Trace.Admissible es ∧
      Partial.run f a p w (money f es)=some (n,z) ∧ us=other f (seen w es) := by
  cases b : Trace.ordered es
  · simp [statement,← Trace.ordered_iff,b]
  cases g : Partial.run f a p w (money f es) with
  | none => simp [statement,b,g]
  | some v =>
    rcases v with ⟨u,k⟩
    simp [statement,← Trace.ordered_iff,b,g,and_assoc]
    intro _ _
    exact eq_comm

theorem currency (f a p w es n z us) (h : statement f a p w es=some (n,z,us)) :
    z.toVictim+z.toProvider+z.covered+z.unused=cash (seen w (money f es)) ∧
    (∀ e ∈ seen w (money f es), e.what.object=.money f.terms.currency) ∧
    ∀ e ∈ us, e.what.object≠.money f.terms.currency := by
  obtain ⟨_,b,rfl⟩ := (audit ..).mp h
  refine ⟨(Partial.conservation _ _ _ _ _ _ _ b).2.2.2,?_,?_⟩
  · intro e p
    exact ((partition ..).1.mp (List.mem_filter.mp p).1).2
  intro e h
  exact ((partition ..).2.mp h).2

def transfer (r f k p w es e) :=
  if accepts r k && Trace.ordered (es++[e]) && eligible f e then
    shift f k p w (money f es) e else none

theorem located (r f k p w es e z) :
    transfer r f k p w es e=some z ↔ r.verified=.yes ∧ r.principal=k.main ∧
      r.subordinate=k.sub ∧ 0<k.main.units ∧ 0<k.sub.units ∧ Trace.Admissible (es++[e]) ∧
      e.what.object=.money f.terms.currency ∧ valid f k w (money f es++[e])=true ∧
      Partial.Transition f k.record p w (money f es) e z := by
  simp [transfer,Defects.if_result,Site.exact,accepts,Trace.ordered_iff,eligible,and_assoc]
theorem principal (r f k p w es e z) (h : transfer r f k p w es e=some z) :
    k.main.deal=r.principal.deal ∧ k.main.source=r.principal.source ∧
    k.sub.deal=r.subordinate.deal ∧ k.sub.source=r.subordinate.source := by
  obtain ⟨_,x,y,_⟩ := (located ..).mp h
  simp [x,y]
end Dogma.Indemnify.Title.Site.Book
