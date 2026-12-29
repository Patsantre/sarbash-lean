import Dogma.PromiseRouted



set_option autoImplicit false
namespace Dogma.Personal.Routes.Choice.Path.Marked
open Promise Tape
open Obligations.Surety (Component)

structure Note where
  part : Component
  action : Action

def row (u : Item Note) : Item Action := ⟨u.uid,u.deal,u.time,u.what.action⟩
def seen (t : Moment) (es : List (Item Note)) := es.filter (fun u => u.time.through t)
def history (t es) := (seen t es).map row
def entries (t es) := (history t es).map (fun e => entry e.what)

def money (x : DebtBalance) :=
  if x.component=.principal then x else
    {x with principal:={x.principal with object:=.money x.currency, conduct:=.doAct, units:=x.due}}

def belongs (c : Cover) (k : Packet) (r : Suit) (e : Item Note) :=
  e.what.part==k.debt.component && unassigned k e.uid &&
  valid c (money k.debt) r k.cut (row e)

def hear (c : Cover) (k : Packet) (t : Moment) (es : List (Item Note)) : Option Balance := do
  let r ← recover c k.debt k.cut
  if c.guaranty.route==.solidary && r.instrument != k.debt.principal.key &&
    k.cut.through t && Trace.ordered (history t es) && (seen t es).all (belongs c k r)
  then applyAll (start k.debt r) (entries t es)
  else none

theorem allowed (c k t es w) : hear c k t es=some w ↔
    ∃ r, recover c k.debt k.cut=some r ∧ c.guaranty.route=.solidary ∧
      r.instrument≠k.debt.principal.key ∧ k.cut.through t=true ∧
      Trace.Admissible (history t es) ∧
      (∀ e ∈ seen t es, e.what.part=k.debt.component ∧ unassigned k e.uid=true ∧
        valid c (money k.debt) r k.cut (row e)=true) ∧
      Course (start k.debt r) (entries t es) w := by
  have test (p : Bool) (y : Option Balance) : (if p then y else none)=some w ↔
      p=true ∧ y=some w := by cases p <;> simp
  simp only [hear,bind,Option.bind_eq_some,test,Bool.and_eq_true,
    beq_iff_eq,bne_iff_ne,Trace.ordered_iff,List.all_eq_true,course,belongs,and_assoc]

theorem conserved (c k t es w) (h : hear c k t es=some w) :
    w.debt.face + incoming (entries t es) = k.debt.due+w.excessD+w.excessP ∧
    w.debt.free + under (entries t es) = amount (prepare c k.debt k.cut) k.debt.due+w.excessP ∧
    w.debt.face ≤ k.debt.due ∧ w.debt.free ≤ amount (prepare c k.debt k.cut) k.debt.due := by
  obtain ⟨r,u,_,_,_,_,_,cs⟩ := (allowed ..).mp h
  obtain ⟨_,_,rfl⟩ := (recover_iff ..).mp u
  simpa only [start,Nat.add_zero] using noDouble _ _ _ ((course ..).mpr cs)

theorem parties (c k t es w) (h : hear c k t es=some w) :
    c.guaranty.id≠k.debt.principal.key ∧ c.guaranty.surety≠k.debt.principal.debtor ∧
    c.guaranty.creditor=k.debt.principal.creditor ∧
    ∀ e∈seen t es, ∀ p, e.what.action=.onBail p →
      e.what.part=k.debt.component ∧ p.forKey=c.guaranty.id ∧
      p.giver=c.guaranty.surety ∧ p.recipient=c.guaranty.creditor ∧
      p.object=.money k.debt.currency ∧ 0<p.units := by
  obtain ⟨r,u,_,z,_,_,vs,_⟩ := (allowed ..).mp h
  obtain ⟨f,_,rfl⟩ := (recover_iff ..).mp u
  obtain ⟨g,_,_,_,_,b,_,_,_,d,l,_⟩ := f
  refine ⟨z,?_,?_,?_⟩
  · simp only [b,d];exact Ne.symm g.1
  · simp only [b,l]
  intro e he p ep
  obtain ⟨part,_,v⟩ := vs e he
  refine ⟨part,?_⟩
  simp only [valid,Bool.and_eq_true,addressed,row,ep,Bond.direct,beq_iff_eq,decide_eq_true_eq] at v
  exact ⟨v.2.1.1.1.1.2,v.2.1.1.1.2,v.2.1.1.2,v.2.1.2,v.2.2⟩

theorem capital (c k t es w) (g : k.debt.component=.principal)
    (h : hear c k t es=some w) : go c k.debt k.cut t (history t es)=some w := by
  obtain ⟨r,u,d,z,q,a,v,p⟩ := (allowed ..).mp h
  have same : window t (history t es)=history t es := by
    have all (x : Item Action) (hx : x ∈ history t es) : x.time.through t=true := by
      obtain ⟨e,m,rfl⟩ := List.mem_map.mp hx
      exact (List.mem_filter.mp m).2
    have aux (xs : List (Item Action)) (hh : ∀ x ∈ xs, x.time.through t=true) :
        window t xs=xs := by
      induction xs with
      | nil => rfl
      | cons y ys ih =>
        have h1 := hh y (by simp)
        have h2 := ih (by intro p hp; exact hh p (by simp [hp]))
        simp [window,h1] at h2 ⊢
        exact h2
    exact aux _ all
  rw [permitted]
  unfold posted
  rw [same]
  refine ⟨r,u,d,g,z,q,a,?_,p⟩
  intro x hx
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp hx
  simpa only [money,g,if_true] using (v e m).2.2
end Dogma.Personal.Routes.Choice.Path.Marked
