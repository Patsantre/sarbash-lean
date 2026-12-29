import Dogma.WindupOfficial
set_option autoImplicit false
namespace Dogma.Windup.Portions.Official
open Cession Cession.Mail
open Law (atSale Acquired licensed)

theorem split {f s} (h : Scope f) (u : Acquired f s) :
    (atClose f.first).credited + s.acquired.b.units + s.prior.b.units = f.first.obligation.units ∧
    s.acquired.b.debtor = f.first.obligation.debtor ∧ s.acquired.b.creditor = f.sale.move.next ∧
    s.acquired.b.creditor ≠ f.first.entry.entity := by
  have i := immutable _ _ _ _ _ ((licensed ..).mpr u)
  have m : (atClose f.first).credited+(atClose f.first).openAmount=f.first.obligation.units :=
    ((settle_iff _ _ _ |>.mp rfl).1)
  have a : s.acquired.b.creditor=f.sale.move.next := by rw [u.2.2.2.2.2.2.2.2.2.1]
  rw [Nat.add_assoc,i.1]
  refine ⟨m,i.2.1,a,?_⟩
  have v := u.2.2.1
  have o : f.first.obligation.creditor=f.sale.move.old := v.2.2.2.1
  rw [a,h.2.2.1,←h.2.1,o]
  exact Ne.symm v.2.2.2.2.1

theorem counted (f r) (h : Supported f r) :
    let money := volume f.first.obligation f.first.entry.when f.first.settled + cash f.later
    received f r + unused f r = money ∧
    received f r + extinguished r + keptAlive r = f.first.obligation.units ∧
    r.entries.map Line.original = f.later.map Ticket.cash ∧
    Trace.Admissible (f.first.settled ++ r.entries.map Line.original) ∧
    r.initial.acquired.b.creditor = f.sale.move.next ∧
    r.initial.acquired.b.creditor ≠ f.first.entry.entity ∧
    r.initial.acquired.b.debtor = f.first.obligation.debtor := by
  obtain ⟨c,e,p,⟨a,b,_⟩,d,g,_⟩ := h
  obtain ⟨count,deb,cr,diff⟩ := split c e
  have amount : (atClose f.first).credited + (atClose f.first).extra =
      volume f.first.obligation f.first.entry.when f.first.settled :=
    ((settle_iff ..).mp rfl).2.1
  have whole := once _ _ _ p
  have record := identified _ _ _ p
  refine ⟨?_,?_,record,by rw [record]; exact c.2.2.2.2.2.2.2.2.2.2.1,cr,diff,deb⟩
  · unfold received unused
    omega
  unfold received extinguished keptAlive
  omega

theorem standing (f r y) (h : Supported f r) : live r = some y ↔
    0 < keptAlive r ∧
    y = {r.initial.acquired with b := {r.initial.acquired.b with units := keptAlive r}} ∧
    y.b.creditor = f.sale.move.next ∧ y.b.creditor ≠ f.first.entry.entity ∧
    y.b.debtor = f.first.obligation.debtor := by
  have parties := (counted f r h).2.2.2.2
  unfold live
  split
  · next eq => simp [eq]
  · next ne =>
    simp only [Option.some.injEq]
    exact ⟨by rintro rfl; exact ⟨Nat.pos_of_ne_zero ne,rfl,parties⟩,fun k => k.2.1.symm⟩


theorem balance {f ys r} (w : evaluate f = some ys) (a : r ∈ ys) :
    received f r + unused f r =
      volume f.first.obligation f.first.entry.when f.first.settled + cash f.later ∧
    received f r + extinguished r + keptAlive r = f.first.obligation.units ∧
    (∀ y, live r = some y ↔ 0 < keptAlive r ∧
      y = {r.initial.acquired with b:={r.initial.acquired.b with units:=keptAlive r}} ∧
      y.b.creditor = f.sale.move.next ∧ y.b.creditor ≠ f.first.entry.entity ∧
      y.b.debtor = f.first.obligation.debtor) := by
  rcases (evaluate_iff ..).mp ⟨ys,w,a⟩ with h|h
  · obtain ⟨xs,a,b⟩ := (Law.evaluate_iff ..).mpr h
    exact Law.balance a b
  exact ⟨(counted f r h).1,(counted f r h).2.1,fun y => standing f r y h⟩

theorem listed (f ys) (h : fromAct f = some ys) :
    ys ≠ [] ∧ ∀ r, r ∈ ys ↔ Supported f r := by
  have valid : Scope f ∧ ∃ s, Acquired f s := by
    cases c : scope f <;> cases d : atSale f <;> simp [fromAct,c,d,guard] at h
    exact ⟨(scope_iff _).mp c,_,(licensed ..).mp d⟩
  have u (r) : r ∈ ys ↔ Supported f r := by
    simp only [← fromAct_iff,h,Option.some.injEq,exists_eq_left']
  refine ⟨?_,u⟩
  obtain ⟨c,t,w⟩ := valid
  obtain ⟨xs,k⟩ := inhabited f f.later c.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have j := (u (attach t xs)).mpr ⟨c,w,k,(settle_iff ..).mp rfl,(settle_iff ..).mp rfl⟩
  intro e
  rw [e] at j
  cases j

end Dogma.Windup.Portions.Official
