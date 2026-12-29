import Dogma.ThirdLossTests


set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Dogma.ThirdLoss.Boundary

def stop (a : Rule) (x : File) (r : Receipts) (z : Record) (t : Test) :=
  ∃ e, evaluate {a with test:=t} x r = some ⟨z,.barred,e⟩

theorem point (a x r z n) : stop a x r z (.material n) ↔
    HistoryLaw a.voice x r z ∧ Within a.scope z ∧ n<z.risk := by
  unfold stop
  rw [barred_iff]
  change (HistoryLaw a.voice x r z ∧ Within a.scope z ∧
    z.actual.full.old+n<z.control.full.old) ↔ _
  constructor
  · rintro ⟨h,p,s⟩
    have k := (losses h).2.1
    exact ⟨h,p,by omega⟩
  · rintro ⟨h,p,s⟩
    have k := (losses h).2.1
    exact ⟨h,p,by omega⟩

theorem zero (a x r z) : stop a x r z (.material 0) ↔ stop a x r z .opportunity := by
  rw [point]
  unfold stop
  rw [barred_iff]
  change _ ↔ HistoryLaw a.voice x r z ∧ Within a.scope z ∧ LostOption z
  constructor
  · rintro ⟨h,p,s⟩
    exact ⟨h,p,z.actual.full.old+1,(missing_iff h _).mpr (by omega)⟩
  · rintro ⟨h,p,w,k⟩
    have q := (missing_iff h w).mp k
    exact ⟨h,p,by omega⟩

theorem monotone (a x r z n m) (k : m≤n) (h : stop a x r z (.material n)) :
    stop a x r z (.material m) := by
  obtain ⟨u,p,s⟩ := (point ..).mp h
  exact (point ..).mpr ⟨u,p,by omega⟩

theorem oneWay (a x r z) (h : stop a x r z .receipts) : stop a x r z .opportunity := by
  obtain ⟨u,p,s⟩ := (barred_iff ..).mp h
  change r.money.old < z.control.drawn.old at s
  have k := (losses u).1
  have b := (losses u).2.2.2.1
  exact (zero ..).mp ((point ..).mpr ⟨u,p,by omega⟩)

open Tests
theorem fifty (v : Voice) :
    check v .receipts (locked 20 50) (cash 45) = some .barred ∧
    check v (.material 5) (locked 20 50) (cash 45) = some .barred ∧
    check v (.material 15) (locked 20 50) (cash 45) = some .unshown ∧
    check v .receipts (locked 20 0) {} = some .unshown ∧
    check v .opportunity (locked 20 0) {} = some .barred := by
  cases v <;> repeat' first | apply And.intro | rfl

end Dogma.ThirdLoss.Boundary
