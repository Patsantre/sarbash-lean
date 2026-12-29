import Dogma.StageExchange

set_option autoImplicit false
namespace Dogma.Exchange.Batch.StageExchange
open ServiceStage (View Row Assigned value earned scheduled moneyGap moneyPast lotPast
  charge charge_full Charged)
open StagePrices (Ledger Tape entries gross visible Retained)
open TierPrice (total pendingDebt)

variable {f : Input} {t : Moment} {w : View}



def NoReturns (xs : Tape) := ∀ x ∈ xs, ∀ id, x.what ≠ .returned id

private theorem rawVolume (b : Bond) (t : Moment) {a ps s xs u}
    (run : StagePrices.Steps a ps s xs u) (no : NoReturns xs) :
    volume b t (entries u) = volume b t (entries s) + volume b t (gross xs) := by
  induction run with
  | nil => simp [gross,volume]
  | @cons s x xs u _ _ ih =>
    rw [ih (fun y m => no y (List.mem_cons_of_mem x m))]
    cases e : x.what with
    | handed => simp [StagePrices.next,e,gross,List.filterMap]
    | accepted =>
      simp only [StagePrices.next,e,entries,List.map_cons,gross,List.filterMap,volume]
      omega
    | returned k => exact False.elim (no x (List.Mem.head _) k e)

theorem transfers (h : Facts f t w) (no : NoReturns (visible f.xs t)) :
    Received f.a.order.lot t (gross (visible f.xs t)) w.z.taken ∧
    Received f.work t (gross (visible f.xs t)) w.z.paid := by
  obtain ⟨⟨s,j,x,y⟩,_⟩ := h
  rw [← received_iff,rawVolume _ _ j.2.2.2 no] at x y
  simpa [entries,volume,← received_iff] using And.intro x y

private theorem lower {d held i ps l r} (a : Assigned d held i ps l r) (x : Row)
    (m : x ∈ l ∨ x ∈ r) : i ≤ x.number := by
  induction a with
  | nil => simp at m
  | received _ _ ih =>
    rcases m with m|m
    · rcases List.mem_cons.mp m with e|k
      · subst x; exact Nat.le_refl _
      · exact Nat.le_of_succ_le (ih (.inl k))
    · exact Nat.le_of_succ_le (ih (.inr m))
  | missing _ _ ih =>
    rcases m with m|m
    · exact Nat.le_of_succ_le (ih (.inl m))
    · rcases List.mem_cons.mp m with e|k
      · subst x; exact Nat.le_refl _
      · exact Nat.le_of_succ_le (ih (.inr k))

private theorem locate {d held i ps l r} (a : Assigned d held i ps l r) (k p : Nat) :
    let x : Row := ⟨i+k,p,d (i+k)⟩
    (x ∈ l ↔ ps.get? k = some p ∧ held (i+k)) ∧
    (x ∈ r ↔ ps.get? k = some p ∧ ¬held (i+k)) := by
  induction a generalizing k with
  | nil => simp
  | @received i q ps l r yes tail ih | @missing i q ps l r yes tail ih =>
    cases k with
    | zero =>
      let x : Row := ⟨i,p,d i⟩
      have a : x ∉ l := fun m => Nat.not_succ_le_self i (lower tail x (.inl m))
      have b : x ∉ r := fun m => Nat.not_succ_le_self i (lower tail x (.inr m))
      dsimp [x] at a b
      simp [a,b,yes,eq_comm]
    | succ k =>
      have ne : i+1+k ≠ i := by omega
      simpa [show i + k.succ = i+1+k by omega,ne] using ih k



theorem stage_iff (h : Facts f t w) (k p : Nat) :
    let x : Row := ⟨k+1,p,f.dates (k+1)⟩
    (x ∈ w.kept ↔ f.a.prices.get? k = some p ∧ Retained f.xs t (k+1)) ∧
    (x ∈ w.rest ↔ f.a.prices.get? k = some p ∧ ¬Retained f.xs t (k+1)) := by
  simpa only [Nat.add_comm 1 k] using locate h.2.1 k p



def due (f : Input) (w : View) := pendingDebt f.work (ServiceStage.balance w)
def payable (f : Input) (t : Moment) (w : View) := pendingDebt f.work (earned f.a w t)

def PartOf (b : Bond) (n : Nat) (x : Option Bond) :=
  (n = 0 ∧ x = none) ∨ (0 < n ∧ x = some {b with units := n})

theorem debt_iff (b n x) : pendingDebt b n = x ↔ PartOf b n x := by
  cases n <;> simp [pendingDebt,PartOf,eq_comm]




theorem due_iff (f t x) :
    (read f t).map (due f) = some x ↔
    ∃ w, Facts f t w ∧ ∃ a : Account, Balances (total w.sheet.kept) w.z.paid a ∧
      PartOf f.work a.openAmount x := by
  cases j : read f t with
  | none => simp [← read_iff,j]
  | some w =>
    simp only [← read_iff,j,Option.some.injEq,Option.map,exists_eq_left',
      ← settle_iff,← debt_iff]
    rfl

theorem payable_iff (f t x) :
    (read f t).map (payable f t) = some x ↔
    ∃ w, Facts f t w ∧ ∃ n,
      Charged (fun r => r.dates.money.earlier t = true) w.kept w.z.paid n ∧
      PartOf f.work n x := by
  cases j : read f t with
  | none => simp [← read_iff,j]
  | some w =>
    have h := (read_iff ..).mp j
    have c := calendar h
    have ch := @ServiceStage.charge_iff (moneyPast t)
      (fun r => r.dates.money.earlier t = true) (fun _ => Iff.rfl)
    simp [← read_iff,j,← ch,← debt_iff,payable,earned,ServiceStage.released,c]

def room (f : Input) (w : View) :=
  min (f.work.units - w.z.paid) (f.work.units - value w)



theorem conserve (h : Facts f t w) :
    w.z.taken + w.rest.length = f.a.qty ∧
    value w + total w.sheet.rest = f.work.units ∧
    w.z.paid + ServiceStage.balance w + room f w = f.work.units ∧
    room f w = StagePrices.room f.a w.sheet := by
  have q := StagePrices.quantities (sound h)
  have sum : value w + total w.sheet.rest = f.work.units := (sound h).price
  have bound := h.2.2.2
  refine ⟨by simpa [ServiceStage.View.sheet] using q,sum,?_,?_⟩
  · unfold ServiceStage.balance room; omega
  · change room f w = min (f.work.units - w.z.paid) (total w.sheet.rest)
    unfold room; omega


def Elapsed (w : View) (t : Moment) :=
  ∀ x ∈ w.kept ++ w.rest, moneyPast t x = true ∧ lotPast t x = true

theorem elapsed (h : Facts f t w) (all : Elapsed w t) :
    earned f.a w t = ServiceStage.balance w ∧ scheduled f.a w t = f.work.units - w.z.paid ∧
    moneyGap w t = room f w := by
  have l (x) (m : x ∈ w.kept) := all x (List.mem_append_of_mem_left _ m)
  have r (x) (m : x ∈ w.rest) := all x (List.mem_append_of_mem_right _ m)
  have sum : total (w.kept.map Row.price) + total (w.rest.map Row.price) = f.work.units :=
    (sound h).price
  have gate : ServiceStage.released f.a w .seller = true := by
    simp [ServiceStage.released,calendar h]
  rw [earned,scheduled,if_pos gate,if_pos gate,charge_full _ _ _ (fun x m => (l x m).1),
    charge_full _ _ _ (fun x m => (all x m).1),List.map_append,StagePrices.totalAppend,sum,
    moneyGap,charge_full (ServiceStage.bothPast t) _ _ (fun x m => (Bool.and_eq_true ..).mpr (r x m))]
  simp only [ServiceStage.balance,ServiceStage.prepaid,room,value,ServiceStage.View.sheet,true_and]
  omega




def toWork (f : Input) (k : Nat) : Option Input :=
  if 0 < k then
    (f.a.prices.mapM (Scale.exact ⟨1,k⟩)).map fun ps => {f with a := {f.a with prices := ps}}
  else none

theorem exactRows {k : Nat} (pos : 0 < k) (xs ps : List Nat) :
    xs.mapM (Scale.exact ⟨1,k⟩) = some ps ↔ ps.map (· * k) = xs := by
  induction xs generalizing ps with
  | nil => cases ps <;> simp [pure]
  | cons p xs ih =>
    rw [List.mapM_cons]
    change ((Scale.mk 1 k).exact p).bind (fun u =>
      (xs.mapM (Scale.exact ⟨1,k⟩)).bind (fun us => some (u::us))) = some ps ↔ _
    cases ps <;> simp [Option.bind_eq_some,Scale.exact_iff,pos,ih]

theorem toWork_iff (f : Input) (k : Nat) (g : Input) :
    toWork f k = some g ↔ 0 < k ∧ ∃ ps : List Nat,
      ps.map (· * k) = f.a.prices ∧ {f with a := {f.a with prices := ps}} = g := by
  by_cases pos : 0 < k
  · simp only [toWork,if_true,Option.map_eq_some',exactRows pos,pos,true_and]
  · simp [toWork,pos]

theorem sameTransfers {k : Nat} {g : Input} (ok : toWork f k = some g) :
    g.work = f.work ∧ g.a.order.lot = f.a.order.lot ∧ g.xs = f.xs ∧
    g.a.prices.map (· * k) = f.a.prices := by
  obtain ⟨_,_,h,rfl⟩ := (toWork_iff ..).mp ok
  exact ⟨rfl,rfl,rfl,h⟩

end Dogma.Exchange.Batch.StageExchange
