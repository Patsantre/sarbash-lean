import Dogma.ServiceStageRights

set_option autoImplicit false




namespace Dogma.Exchange.Batch.StageMaturity
open ServiceStage
open TierPrice (Table total)
variable {f : File} {w : View} {t : Moment}

def numbers (rs : List Row) := rs.map Row.number

def includes (rs : List Row) (ids : List Nat) :=
  ids.all fun i => decide (i ∈ numbers rs)

theorem includes_iff (rs ids) :
    includes rs ids = true ↔ ∀ i ∈ ids, i ∈ numbers rs := by
  simp [includes,List.all_eq_true]

theorem take_mono {i j : Nat} (le : i ≤ j) (rs : List Row) :
    ∀ x ∈ rs.take i, x ∈ rs.take j := by
  induction rs generalizing i j with
  | nil => simp
  | cons r rs ih =>
    cases i with
    | zero => simp
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.take_cons_succ,List.forall_mem_cons]
        exact ⟨.head _,fun x m => .tail _ (ih (Nat.le_of_succ_le_succ le) x m)⟩

theorem sub_take (rs : List Row) (k : Nat) : ∀ x ∈ rs.take k, x ∈ rs := by
  have h := take_mono (Nat.le_max_left k rs.length) rs
  rwa [List.take_length_le (Nat.le_max_right k rs.length)] at h

theorem names_mono {i j : Nat} (le : i ≤ j) (rs : List Row) :
    ∀ x ∈ numbers (rs.take i), x ∈ numbers (rs.take j) := by
  intro x m
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
  exact List.mem_map_of_mem _ (take_mono le rs r hr)


def bought (a : Table) (w : View) :=
  (TierPrice.account (w.sheet.table a) w.z).covered

theorem bought_iff (h : Facts f t w) (k : Nat) :
    w.z.taken + k ≤ bought f.a w ↔ k ≤ w.rest.length ∧
      value w + total (w.sheet.rest.take k) ≤ w.z.paid := by
  have s := sound h
  have sz := StagePrices.quantities s
  change w.sheet.z.taken + (w.rest.map Row.price).length = f.a.qty at sz
  rw [List.length_map] at sz
  change w.sheet.z.taken + k ≤ TierPrice.bought (w.sheet.table f.a).prices w.z.paid ↔ _
  rw [TierPrice.bought_iff,StagePrices.faceCost s k]
  change (_ ≤ (w.sheet.kept ++ w.sheet.rest).length ∧ _) ↔ _
  rw [s.length]
  exact and_congr (by omega) Iff.rfl

def funded (a : Table) (w : View) (ids : List Nat) :=
  decide (w.z.taken + ids.length ≤ bought a w) &&
    includes (w.rest.take (bought a w - w.z.taken)) ids




def Funded (w : View) (ids : List Nat) :=
  ∃ k, ids.length ≤ k ∧ k ≤ w.rest.length ∧
    value w + total (w.sheet.rest.take k) ≤ w.z.paid ∧
    ∀ i ∈ ids, i ∈ numbers (w.rest.take k)

theorem funded_iff (h : Facts f t w) (ids) :
    funded f.a w ids = true ↔ Funded w ids := by
  simp only [funded,Bool.and_eq_true,decide_eq_true_eq,includes_iff]
  constructor
  · rintro ⟨size,mem⟩
    obtain ⟨n,p⟩ := (bought_iff h (bought f.a w - w.z.taken)).mp (by omega)
    exact ⟨_,by omega,n,p,mem⟩
  · rintro ⟨k,size,n,p,mem⟩
    have le := (bought_iff h k).mpr ⟨n,p⟩
    exact ⟨by omega,fun i m => names_mono (by omega) _ i (mem i m)⟩

def Parties (a : Table) (x : Claim) := x.side = .buyer ∧ TierPrice.addressed a x

def Proper (a : Table) (w : View) (x : Claim) (ids : List Nat) :=
  x.amount = ids.length ∧ 0 < ids.length ∧ ids.length ≤ w.rest.length ∧
  (divisible a.order = true ∨ ids.length = a.qty) ∧ EventKeys.Unique ids ∧
  ∀ i ∈ ids, i ∈ numbers w.rest

def Timed (f : File) (w : View) (t : Moment) (ids : List Nat) :=
  Released f.a w .buyer ∧ ∀ i ∈ ids, (f.dates i).supply.earlier t = true

def permits (f : File) (w : View) (t : Moment) (x : Claim) (ids : List Nat) :=
  Parties f.a x ∧ Proper f.a w x ids ∧ Funded w ids ∧ Timed f w t ids

def named (a : Table) (x : Claim) := x.side == .buyer && allowedClaim a.order x

def sized (a : Table) (w : View) (x : Claim) (ids : List Nat) :=
  x.amount == ids.length && decide (0 < ids.length ∧ ids.length ≤ w.rest.length) &&
    (divisible a.order || ids.length == a.qty) && EventKeys.distinct ids && includes w.rest ids

def due (f : File) (w : View) (t : Moment) (ids : List Nat) :=
  released f.a w .buyer && ids.all (fun i => (f.dates i).supply.earlier t)

def decideIds (f : File) (w : View) (t : Moment) (x : Claim) (ids : List Nat) : Answer :=
  if !named f.a x then .wrongParty
  else if !sized f.a w x ids then .amount
  else if !funded f.a w ids then .insufficient
  else if due f w t ids then .pass else .early

def courtIds (f : File) (t : Moment) (x : Claim) (ids : List Nat) :=
  (read f t).map fun w => decideIds f w t x ids

def ask (f : File) (t : Moment) (ids : List Nat) :=
  courtIds f t (goodsClaim f.a.order ids.length) ids


def Grounds (f : File) (w : View) (t : Moment) (x : Claim) (ids : List Nat) : Answer → Prop
  | .wrongParty => ¬ Parties f.a x
  | .amount => Parties f.a x ∧ ¬ Proper f.a w x ids
  | .insufficient => Parties f.a x ∧ Proper f.a w x ids ∧ ¬ Funded w ids
  | .early => Parties f.a x ∧ Proper f.a w x ids ∧ Funded w ids ∧ ¬ Timed f w t ids
  | .pass => permits f w t x ids
  | .suspension => False

theorem decision_iff (h : Facts f t w) (x ids ans) :
    decideIds f w t x ids = ans ↔ Grounds f w t x ids ans := by
  have p : named f.a x = true ↔ Parties f.a x := by
    simp [named,Parties,allowedClaim,TierPrice.addressed,and_assoc]
  have a : sized f.a w x ids = true ↔ Proper f.a w x ids := by
    simp [sized,Proper,EventKeys.distinct_iff,includes_iff,and_assoc]
  have d : due f w t ids = true ↔ Timed f w t ids := by
    simp [due,Timed,released_iff,List.all_eq_true]
  unfold decideIds
  repeat' split
  all_goals cases ans <;> simp only [Grounds,permits,← funded_iff h,← p,← a,← d] <;> simp_all

theorem courtIds_iff (f t x ids ans) :
    courtIds f t x ids = some ans ↔ ∃ w, Facts f t w ∧ Grounds f w t x ids ans := by
  cases e : read f t with
  | none => simp [courtIds,← read_iff,e]
  | some v => simp [courtIds,← read_iff,e,decision_iff ((read_iff ..).mp e)]

theorem ask_iff (h : Facts f t w) (ids) :
    ask f t ids = some .pass ↔
      Proper f.a w (goodsClaim f.a.order ids.length) ids ∧ Funded w ids ∧ Timed f w t ids := by
  simp only [ask,courtIds,(read_iff ..).mpr h,Option.map,Option.some.injEq,decision_iff h]
  exact and_iff_right ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem paid_iff (h : Facts f t w) (paid : w.z.paid = f.a.face) (ids) :
    ask f t ids = some .pass ↔
      Proper f.a w (goodsClaim f.a.order ids.length) ids ∧
      ∀ i ∈ ids, (f.dates i).supply.earlier t = true := by
  have s := sound h
  have ok : Released f.a w .buyer :=
    .inr ⟨paid.symm ▸ s.pricePos,.inr paid⟩
  rw [ask_iff h]
  refine and_congr_right fun p => ?_
  have money : Funded w ids := by
    refine ⟨w.rest.length,p.2.2.1,Nat.le_refl _,?_,by rw [List.take_length]; exact p.2.2.2.2.2⟩
    have len : w.sheet.rest.length = w.rest.length := List.length_map ..
    rw [← len,List.take_length,paid]
    exact Nat.le_of_eq s.price
  simp [Timed,ok,money]

end Dogma.Exchange.Batch.StageMaturity
