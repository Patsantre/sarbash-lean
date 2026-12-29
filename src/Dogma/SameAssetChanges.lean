import Dogma.SameAssetTransfer




set_option autoImplicit false

namespace Dogma.Reserve.SameAsset
open Steps (Action History Policy Book)

def move (src dst : Thing) : Action → Action
  | .event k => .event k
  | .money k m => .money k {m with asset := exchange src dst m.asset}

def movements (f : File) (a : Thing) (xs : History) :=
  xs.map (edit (move f.pact.asset a))

private theorem adjustment_units {f u} (h : InKind.Itemized f u) {a}
    (ok : admitted a = true) (i t e) :
    adjustment (inUnits f a).pact i t e = adjustment f.pact i t e := by
  have adm := ((given_iff ..).mp h.1).2.2.1
  simp [adjustment,inUnits,adm,ok]

theorem entry_units {f u} (h : InKind.Itemized f u) {a} (ok : admitted a = true)
    (p : Policy) (b : Book) (e : Steps.Entry) :
    Steps.applyEvent (inUnits f a).pact p b (edit (move f.pact.asset a) e) =
      Steps.applyEvent f.pact p b e := by
  cases e with
  | mk uid d t op =>
    cases op with
    | event k =>
      simp only [Steps.applyEvent,edit,move,adjustment_units h ok]
    | money k m =>
      have same (i) : Steps.matchesCredit (inUnits f a).pact i
          {m with asset := exchange f.pact.asset a m.asset} = Steps.matchesCredit f.pact i m := by
        apply Bool.eq_iff_iff.mpr
        rw [Steps.credit,Steps.credit]
        simp [inUnits,exchange_iff,shift]
      simp only [Steps.applyEvent,edit,move,same]

theorem progress_units {f u} (h : InKind.Itemized f u) {a} (ok : admitted a = true)
    (p : Policy) (b : Book) (xs : History) :
    Steps.progress (inUnits f a).pact p b (movements f a xs) =
      Steps.progress f.pact p b xs := by
  unfold movements
  induction xs generalizing b with
  | nil => rfl
  | cons e xs ih => simp only [List.map,Steps.progress,entry_units h ok,ih]

theorem plan_units {f u} (h : InKind.Itemized f u) {a} (ok : admitted a = true)
    (p : Policy) (xs : History) (t) :
    Steps.evaluate (inUnits f a).pact (inUnits f a).funding p (movements f a xs) t =
      Steps.evaluate f.pact f.funding p xs t := by
  have now : Steps.sliceAt (movements f a xs) t = movements f a (Steps.sliceAt xs t) :=
    filter_edit ..
  have order : Trace.ordered (movements f a (Steps.sliceAt xs t)) =
      Trace.ordered (Steps.sliceAt xs t) := order_edit ..
  have same : (movements f a (Steps.sliceAt xs t)).all (fun e =>
        e.deal == (inUnits f a).pact.deal && (inUnits f a).funding.time.earlier e.time) =
      (Steps.sliceAt xs t).all (fun e =>
        e.deal == f.pact.deal && f.funding.time.earlier e.time) := by
    apply Bool.eq_iff_iff.mpr
    simp [movements,List.all_eq_true,edit,inUnits]
  simp only [Steps.evaluate,now,given_units h ok,order,same,progress_units h ok]
  rfl

theorem changes_transfer {f t} (h : InKind.Itemized f t) {a} (ok : Transferable a)
    (p : Policy) (xs : History) :
    InKind.changes (inUnits f a) p (movements f a xs) t = InKind.changes f p xs t := by
  simp only [InKind.changes,(InKind.exact ..).mpr (scope_units h ok),
    (InKind.exact ..).mpr h,plan_units h (delivery_kind ok).1]
  rfl


theorem changes_iff {f t} (h : InKind.Itemized f t) {a} (ok : Transferable a)
    (p : Policy) (xs : History) (b : Book) :
    InKind.changes (inUnits f a) p (movements f a xs) t = some b ↔
      occurs f.pact f.funding f.trigger t = false ∧ Steps.Plan f.pact f.funding p xs t b := by
  rw [changes_transfer h ok,InKind.sameSteps]
  exact and_iff_right h

end Dogma.Reserve.SameAsset
