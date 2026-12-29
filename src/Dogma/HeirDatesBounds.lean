import Dogma.HeirDatesPayment


set_option autoImplicit false

namespace Dogma.Personal.Transfer.Heirs.HeirPortion.Dates
open Promise
open History (Line Amounts)
theorem stock (a) (ok : Valid a) :
    Received a.h.main.source.debt a.h.cut (History.earlier a.h) (History.fromDebtor a.h) ∧
    History.fromDebtor a.h + (History.prior a.h).here + due a = a.h.main.source.debt.units ∧
    a.h.cover.spent = used a ∧ (∀ l, ceiling a = some l → used a ≤ l) := by
  have s : a.h.cover.spent = used a := ok.spent.1
  have v := ok.funded
  refine ⟨(received_iff ..).mp rfl,?_,s,?_⟩
  · rw [due,History.due]; omega
  rw [← s]; exact ok.spent.2

theorem available (a l) (ok : Valid a) (cap : ceiling a = some l) :
    History.maximum a.h = min (due a) (l - used a) := by
  rw [History.ownLimit _ _ cap,due,History.due,(stock _ ok).2.2.1]

theorem room_iff (a q) (ok : Valid a) : q ≤ History.maximum a.h ↔ Fits a q := by
  obtain ⟨_,eq,_,room⟩ := stock a ok
  cases cap : ceiling a with
  | none => simp [Fits,cap,unlimited _ cap]; omega
  | some l =>
    have s := room l cap
    simp [Fits,cap,available _ _ ok cap]
    omega

theorem writ_iff (a r) : demandAt a = some r ↔
    Valid a ∧ Within a.h.cover (History.net a.h) a.h.cut ∧
    r = History.Writ a.h r.qty ∧ 0 < r.qty ∧ Fits a r.qty ∧ ¬ Fits a (r.qty+1) := by
  rw [demandAt_iff]
  constructor
  · rintro ⟨c,v,p,rfl⟩
    exact ⟨c,v,rfl,p,(room_iff _ _ c).mp (Nat.le_refl _),
      fun bad => Nat.not_succ_le_self _ ((room_iff _ _ c).mpr bad)⟩
  rintro ⟨c,v,id,p,f,g⟩
  rw [← room_iff _ _ c] at f g
  have s : r.qty = History.maximum a.h := by omega
  exact ⟨c,v,by omega,id.trans (congrArg (History.Writ a.h) s)⟩

theorem volumeAt (a p t k e w z) (ok : passAt a p t k e = some (w,z)) :
    let q := z.successor.units
    0 < q ∧ q = min (History.maximum a.h) e.what.units ∧
    History.fromDebtor a.h + (History.prior a.h).here + q + z.held = a.h.main.source.debt.units ∧
    (∀ l, ceiling a = some l → used a + q ≤ l) ∧
    q + w.excessP = e.what.units ∧ w.debt.free + q = History.maximum a.h ∧
    w.debt.face = z.held ∧ w.excessD = 0 := by
  obtain ⟨c,_,_,proc⟩ := (cash_iff ..).mp ok
  obtain ⟨_,_,_,_,zero,ex,face,rest,free⟩ := Single.credited _ _ _ _ _ _ _ _ proc
  have old := (stock _ c).2.1
  have bound : z.successor.units ≤ History.maximum a.h := by
    rw [History.maximum,← free]; exact Nat.le_add_left ..
  have result := (Transfer.together ..).mpr ((Single.trace ..).mp proc).2.2
  have sz := (extent _ _ _ result).2.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,pos,_⟩,_⟩ := ((title ..).mp result).1
  unfold due at old
  exact ⟨sz ▸ pos,Single.proceeds _ _ _ _ _ _ _ _ proc,by omega,
    ((room_iff _ _ c).mp bound).2,ex,free,face.symm,zero⟩

theorem amounts_iff (a cash q left extra) (c : Valid a) :
    Portion a cash q left extra ↔
      q = min (History.maximum a.h) cash ∧ q + left = due a ∧ q + extra = cash := by
  obtain ⟨_,eq,_,room⟩ := stock a c
  cases cap : ceiling a with
  | none => simp [Portion,cap,unlimited _ cap]; omega
  | some l =>
    have bound := room l cap
    simp [Portion,cap,available _ _ c cap]
    omega

theorem share_iff (a p t k e q left extra) :
    (∃ w z, passAt a p t k e = some (w,z) ∧
      z.successor.units = q ∧ z.held = left ∧ w.excessP = extra) ↔
    Payable a p t k e ∧ Portion a e.what.units q left extra := by
  constructor
  · rintro ⟨w,z,run,rfl,rfl,rfl⟩
    have ready := ((passAt_iff ..).mp run).1
    obtain ⟨_,m,eq,_,ex,_⟩ := volumeAt _ _ _ _ _ _ _ run
    have d := (stock _ ready.1).2.1
    exact ⟨ready,(amounts_iff _ _ _ _ _ ready.1).mpr ⟨m,by omega,ex⟩⟩
  rintro ⟨ready,nums⟩
  obtain ⟨m,b,d⟩ := (amounts_iff _ _ _ _ _ ready.1).mp nums
  refine ⟨_,_,(passAt_iff ..).mpr ⟨ready,rfl⟩,m.symm,?_,?_⟩
  · change due a - min (History.maximum a.h) e.what.units = left
    omega
  change e.what.units - min (History.maximum a.h) e.what.units = extra
  omega



def Outcome (a : Input) (p : Mortal.Profile) (f : Option File)
    (t : Moment) (k : Key) (e : Item Delivery) (y : History.Answer) :=
  let h := a.h
  let effect := fun w z => Payable a p t k e ∧
    History.figures (History.net h) h.main.terms e
      (History.Writ h (History.maximum h)) = (w,z)
  (y.barred = true ↔ History.Linked h) ∧
  (∀ r, y.request = some r ↔ Valid a ∧ Within h.cover (History.net h) h.cut ∧
    r = History.Writ h r.qty ∧ 0 < r.qty ∧ Fits a r.qty ∧ ¬ Fits a (r.qty+1)) ∧
  (∀ w z, y.title = some (w,z) ↔ effect w z) ∧
  ∀ d, y.detail = some d ↔ ∃ g w z, f = some g ∧ g.shape = p ∧ History.Inventory h g ∧
    effect w z ∧ History.accountOf h g e w z = d

private theorem sameOption {α : Type} (x y : Option α)
    (v : ∀ z, y = some z ↔ x = some z) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => exact (v b).mp rfl
  | some b => exact ((v b).mpr rfl).symm

theorem answer_iff (a p f t k e y) :
    answer a p f t k e = y ↔ Outcome a p f t k e y := by
  have ok : Outcome a p f t k e (answer a p f t k e) := by
    refine ⟨barredAt_iff ..,fun r => writ_iff ..,fun w z => passAt_iff ..,?_⟩
    intro d
    simp only [record_iff,passAt_iff]
  constructor
  · rintro rfl; exact ok
  intro h
  have b := Bool.eq_iff_iff.mpr (ok.1.trans h.1.symm)
  have r := sameOption _ _ (fun v => (h.2.1 v).trans (ok.2.1 v).symm)
  have m := sameOption _ _ (fun (w,z) => (h.2.2.1 w z).trans (ok.2.2.1 w z).symm)
  have d := sameOption _ _ (fun v => (h.2.2.2 v).trans (ok.2.2.2 v).symm)
  have ext (x y : History.Answer) (b : x.barred = y.barred) (r : x.request = y.request)
      (m : x.title = y.title) (d : x.detail = y.detail) : x = y := by
    cases x; cases y
    rw [History.Answer.mk.injEq]
    exact ⟨b,r,m,d⟩
  exact ext _ _ b r m d


end Dogma.Personal.Transfer.Heirs.HeirPortion.Dates
