import Dogma.OffsetExchangeSame
set_option autoImplicit false
namespace Dogma.Offset.Register.Exchange.Same



def trial (r : Registry) (p : Policy) (e : Event) (i : Key)
    (x y : Item Delivery) (t : Moment) : Option (Ledger × Ledger) := do
  let xs := [e,event x,event y]
  guard (paired x y && (step r p {} e==some (.net i x.what.forKey y.what.forKey x.what.units)) &&
     through xs t==xs)
  let cashSide ← report (ban r i) p xs t
  let setoff ← report r p [e] t
  return (cashSide,setoff)

def Plan (r : Registry) (p : Policy) (e : Event) (i : Key)
    (x y : Item Delivery) (t : Moment) (a b : Ledger) :=
  Crossed x y ∧
  step r p {} e=some (.net i x.what.forKey y.what.forKey x.what.units) ∧
  through [e,event x,event y] t=[e,event x,event y] ∧
  Trace.Admissible [e,event x,event y] ∧
  run (ban r i) p {} [e,event x,event y]=some a ∧ run r p {} [e]=some b

theorem whole (e : Event) (x y t) (h : through [e,event x,event y] t=[e,event x,event y]) :
    through [e] t=[e] := by
  cases a : e.time.through t <;> cases u : x.time.through t <;> cases w : y.time.through t <;>
    simp [through,event,a,u,w] at h ⊢

theorem ordinary (r : Registry) (p : Policy) (es : List Event) (t : Moment) (z : Ledger)
    (h : through es t=es) :
    report r p es t=some z ↔ Trace.Admissible es ∧ run r p {} es=some z := by
  rw [report_iff,h,runs]

theorem casesOfTrial (r p e i x y t a b) :
    trial r p e i x y t=some (a,b) ↔ Plan r p e i x y t a b := by
  have eq : trial r p e i x y t=some (a,b) ↔
    Crossed x y ∧ step r p {} e=some (.net i x.what.forKey y.what.forKey x.what.units) ∧
    through [e,event x,event y] t=[e,event x,event y] ∧
    report (ban r i) p [e,event x,event y] t=some a ∧ report r p [e] t=some b := by
    simp [trial,guard,paired_iff,Option.bind_eq_some,and_assoc]
  rw [eq]
  unfold Plan
  apply and_congr_right;intro _
  apply and_congr_right;intro _
  apply and_congr_right;intro full
  rw [ordinary _ _ _ _ _ full,ordinary _ _ _ _ _ (whole _ _ _ _ full)]
  have one : Trace.Admissible [e] := (Trace.ordered_iff ..).mp rfl
  simp [one,and_assoc]

theorem sameCase (r p e i x y t a b) (ok : trial r p e i x y t=some (a,b)) :
    step (ban r i) p {} e=some (.stop i) ∧
    (∀ j,left r a j=left r b j) ∧
    a.money x.what.forKey>b.money x.what.forKey ∧ a.money y.what.forKey>b.money y.what.forKey ∧
    a.offset x.what.forKey<b.offset x.what.forKey ∧ a.offset y.what.forKey<b.offset y.what.forKey := by
  obtain ⟨match_,valid,_,_,u,v⟩ := (casesOfTrial ..).mp ok
  have failed := (switched _ _ _ _ _ _ _ _ valid).1
  exact ⟨failed,comparison (ban r i) r rfl p {} e i x y match_.1 match_.2.1 failed valid a b u v⟩

end Dogma.Offset.Register.Exchange.Same
