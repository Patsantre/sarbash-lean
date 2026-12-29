import Dogma.StageMaturity

set_option autoImplicit false
namespace Dogma.Exchange.Batch.StageMaturity
open ServiceStage
variable {f : File} {w : View} {t : Moment}


theorem open_iff (h : Facts f t w) (i : Nat) :
    i ∈ numbers w.rest ↔ 0 < i ∧ i ≤ f.a.qty ∧ ¬ StagePrices.Retained f.xs t i := by
  have aux {d keep j ps l r} (s : Assigned d keep j ps l r) :
      i ∈ numbers r ↔ j ≤ i ∧ i < j + ps.length ∧ ¬ keep i := by
    induction s with
    | nil => simp [numbers]; omega
    | @received j p ps l r yes _ ih =>
      rw [ih,List.length_cons]
      by_cases e : i = j
      · subst i; simp [yes]
      · exact and_congr (by omega) (and_congr (by omega) Iff.rfl)
    | @missing j p ps _l r no _ ih =>
      change i ∈ j :: numbers r ↔ _
      rw [List.mem_cons,ih,List.length_cons]
      by_cases e : i = j
      · subst i; simp [no]; omega
      · rw [or_iff_right e]
        exact and_congr (by omega) (and_congr (by omega) Iff.rfl)
  rw [aux h.2.2.2.2.2,h.1.2.2.1]
  exact and_congr (by omega) (and_congr (by omega) Iff.rfl)

private theorem rest_info {d keep j ps l r} (s : Assigned d keep j ps l r) :
    EventKeys.Unique (numbers r) ∧
    ∀ x ∈ r, j ≤ x.number ∧ x.dates = d x.number := by
  induction s with
  | nil => exact ⟨.nil,by simp⟩
  | received _ _ ih =>
    exact ⟨ih.1,fun x m => ⟨Nat.le_of_succ_le (ih.2 x m).1,(ih.2 x m).2⟩⟩
  | @missing j p _ps _l r _ _ ih =>
    refine ⟨.add ?_ ih.1,?_⟩
    · intro m
      obtain ⟨x,hx,e⟩ := List.mem_map.mp m
      change x.number = j at e
      have := (ih.2 x hx).1
      omega
    · rw [List.forall_mem_cons]
      exact ⟨⟨Nat.le_refl _,rfl⟩,fun x m => ⟨Nat.le_of_succ_le (ih.2 x m).1,(ih.2 x m).2⟩⟩

private theorem uniqueFirst {rs : List Row} (u : EventKeys.Unique (numbers rs)) (k : Nat) :
    EventKeys.Unique (numbers (rs.take k)) := by
  induction rs generalizing k with
  | nil => rw [List.take_nil]; exact .nil
  | cons r rs ih =>
    cases k with
    | zero => exact .nil
    | succ k =>
      cases u with
      | add miss tail =>
        refine .add ?_ (ih tail k)
        intro m
        obtain ⟨x,hx,e⟩ := List.mem_map.mp m
        exact miss (List.mem_map.mpr ⟨x,sub_take rs k _ hx,e⟩)

private theorem lengthFirst (rs : List Row) (n : Nat) :
    (numbers (rs.take n)).length = min n rs.length := by
  simp only [numbers,List.length_map]
  induction rs generalizing n with
  | nil => simp
  | cons r rs ih =>
    cases n with
    | zero => simp
    | succ n => rw [List.take_cons_succ,List.length_cons,ih,List.length_cons]; omega

private theorem card {ids : List Nat} (u : EventKeys.Unique ids)
    (ks : List Nat) (sub : ∀ i ∈ ids, i ∈ ks) : ids.length ≤ ks.length := by
  have erase (x : Nat) (xs : List Nat) :
      (xs.filter (· != x)).length ≤ xs.length ∧
      (x ∈ xs → (xs.filter (· != x)).length < xs.length) := by
    induction xs with
    | nil => simp
    | cons y ys ih =>
      by_cases e : y = x
      · subst y; simp [List.filter]; omega
      · rw [List.filter_cons_of_pos (p := fun k => k != x) ys ((bne_iff_ne ..).mpr e)]
        simp only [List.length_cons,List.mem_cons,or_iff_right (Ne.symm e),Nat.succ_le_succ_iff,Nat.succ_lt_succ_iff]
        exact ih
  induction u generalizing ks with
  | nil => exact Nat.zero_le _
  | @add i ids fresh _ ih =>
    rw [List.forall_mem_cons] at sub
    have s := ih (ks.filter (· != i)) (by
      intro j m
      exact List.mem_filter.mpr ⟨sub.2 _ m,(bne_iff_ne ..).mpr (fun e => fresh (e ▸ m))⟩)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt s ((erase i ks).2 sub.1))


def collect (f : File) (w : View) (t : Moment) :=
  if released f.a w .buyer then
    (numbers (w.rest.take (bought f.a w - w.z.taken))).filter
      (fun i => (f.dates i).supply.earlier t)
  else []



def availableIds (f : File) (t : Moment) :=
  if divisible f.a.order then (read f t).map fun w => collect f w t else none

theorem collect_iff (f w t i) :
    i ∈ collect f w t ↔ Released f.a w .buyer ∧
      i ∈ numbers (w.rest.take (bought f.a w - w.z.taken)) ∧
      (f.dates i).supply.earlier t = true := by
  cases e : released f.a w .buyer <;> simp [collect,← released_iff,e,List.mem_filter]

theorem selection_iff (h : Facts f t w) (div : divisible f.a.order = true) (ids) :
    ask f t ids = some .pass ↔
      0 < ids.length ∧ EventKeys.Unique ids ∧ ∀ i ∈ ids, i ∈ collect f w t := by
  rw [ask_iff h,← funded_iff h]
  simp only [funded,Bool.and_eq_true,decide_eq_true_eq,includes_iff,collect_iff]
  constructor
  · rintro ⟨⟨_,pos,_,_,u,_⟩,⟨_,sub⟩,gate,d⟩
    exact ⟨pos,u,fun i m => ⟨gate,sub i m,d i m⟩⟩
  · rintro ⟨pos,u,ok⟩
    have sub := fun i m => (ok i m).2.1
    have len := card u _ sub
    rw [lengthFirst] at len
    have gate : Released f.a w .buyer := by
      cases ids with
      | nil => cases pos
      | cons x xs => exact (ok x (.head _)).1
    refine ⟨⟨rfl,pos,by omega,.inl div,u,?_⟩,⟨by omega,sub⟩,gate,fun i m => (ok i m).2.2⟩
    intro i m
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (sub i m)
    exact List.mem_map_of_mem _ (sub_take _ _ _ hr)

theorem available_iff (f t ids) :
    availableIds f t = some ids ↔
    divisible f.a.order = true ∧ ∃ w, Facts f t w ∧ ids = collect f w t := by
  cases d : divisible f.a.order <;> cases r : read f t <;>
    simp [availableIds,d,← read_iff,r,eq_comm]

theorem fullList (h : Facts f t w) (paid : w.z.paid = f.a.face) :
    collect f w t = (numbers w.rest).filter (fun i => (f.dates i).supply.earlier t) := by
  have gate : Released f.a w .buyer := .inr ⟨paid.symm ▸ (sound h).pricePos,.inr paid⟩
  have cover := (bought_iff h w.rest.length).mpr (by
    have len : w.sheet.rest.length = w.rest.length := List.length_map ..
    rw [← len,List.take_length,paid]
    exact ⟨Nat.le_refl _,Nat.le_of_eq (sound h).price⟩)
  rw [collect,if_pos ((released_iff ..).mpr gate),List.take_length_le (by omega)]

theorem allMature_iff (h : Facts f t w) (paid : w.z.paid = f.a.face)
    (div : divisible f.a.order = true) (ids) :
    ask f t ids = some .pass ↔ 0 < ids.length ∧ EventKeys.Unique ids ∧
      ∀ i ∈ ids, (0 < i ∧ i ≤ f.a.qty ∧ ¬ StagePrices.Retained f.xs t i) ∧
        (f.dates i).supply.earlier t = true := by
  simp only [selection_iff h div,fullList h paid,List.mem_filter,open_iff h]



theorem legacy_iff (h : Facts f t w) (n : Nat) (le : n ≤ w.rest.length) :
    ask f t (numbers (w.rest.take n)) = some .pass ↔
    court f t (goodsClaim f.a.order n) = some .pass := by
  have info := rest_info h.2.2.2.2.2
  have len := (lengthFirst w.rest n).trans (Nat.min_eq_left le)
  have sub : ∀ i ∈ numbers (w.rest.take n), i ∈ numbers w.rest := by
    intro i m
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
    exact List.mem_map_of_mem _ (sub_take _ _ _ hr)
  have dt : (∀ i ∈ numbers (w.rest.take n), (f.dates i).supply.earlier t = true) ↔
      ∀ r ∈ w.rest.take n, r.dates.supply.earlier t = true := by
    constructor
    · intro d r m
      rw [(info.2 r (sub_take _ _ _ m)).2]
      exact d _ (List.mem_map_of_mem _ m)
    · intro d i m
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
      rw [← (info.2 r (sub_take _ _ _ hr)).2]
      exact d r hr
  have cv : Funded w (numbers (w.rest.take n)) ↔
      value w + TierPrice.total (w.sheet.rest.take n) ≤ w.z.paid := by
    constructor
    · intro pay
      have b := (Bool.and_eq_true ..).mp ((funded_iff h _).mpr pay)
      exact ((bought_iff h n).mp (len ▸ of_decide_eq_true b.1)).2
    · intro pay
      exact ⟨n,Nat.le_of_eq len,le,pay,fun _ m => m⟩
  have sz : w.sheet.rest.length = w.rest.length := List.length_map ..
  rw [ask_iff h,buyer h,cv,Proper,Timed,dt]
  simp only [goodsClaim,uniqueFirst info.1,sz,len,le,sub,true_and,and_true]
  rw [and_iff_left sub,and_comm (a:=0 < n),and_assoc]



theorem ownCover (h : Facts f t w) {ids : List Nat} (yes : ask f t ids = some .pass) :
    value w < w.z.paid := by
  obtain ⟨proper,⟨k,len,sz,pay,_⟩,_⟩ := (ask_iff h ids).mp yes
  have s := sound h
  have pos := proper.2.1
  have bound : w.sheet.z.taken + k ≤ (w.sheet.kept ++ w.sheet.rest).length := by
    have eq : w.sheet.rest.length = w.rest.length := List.length_map ..
    rw [List.length_append,s.count,eq]
    exact Nat.add_le_add_left sz _
  have strict := TierPrice.strictCost _ s.positive w.sheet.z.taken _ (by omega) bound
  change TierPrice.cost (w.sheet.table f.a).prices w.sheet.z.taken <
    TierPrice.cost (w.sheet.table f.a).prices (w.sheet.z.taken + k) at strict
  rw [StagePrices.keptCost s,StagePrices.faceCost s] at strict
  exact Nat.lt_of_lt_of_le strict pay

theorem beforeDates (h : Facts f t w)
    (future : ∀ r ∈ w.rest, t.earlier r.dates.supply = true) (ids) :
    ask f t ids ≠ some .pass := by
  intro yes
  obtain ⟨proper,_,_,due⟩ := (ask_iff h ids).mp yes
  have pos := proper.2.1
  cases ids with
  | nil => cases pos
  | cons i tail =>
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (proper.2.2.2.2.2 i (.head _))
    have d := due r.number (.head _)
    rw [← ((rest_info h.2.2.2.2.2).2 r hr).2] at d
    have bad := Moment.trans d (future r hr)
    rw [Moment.before_iff] at bad
    omega

theorem noGoods (h : Facts f t w) (zero : w.z.taken = 0) (n : Nat) :
    court f t (priceClaim f.a.order n) ≠ some .pass := by
  have len : w.sheet.kept.length = 0 := (sound h).count.trans zero
  have lim := (ceilings h 1).2.1
  simp only [value,ServiceStage.balance,List.eq_nil_of_length_eq_zero len,TierPrice.total,Nat.zero_sub] at lim
  rw [Ne,seller h]
  omega

theorem opposite (f t ids n) :
    ¬ (ask f t ids = some .pass ∧ court f t (priceClaim f.a.order n) = some .pass) := by
  rintro ⟨a,b⟩
  obtain ⟨w,h,_⟩ := (court_iff ..).mp b
  have paid := ownCover h a
  obtain ⟨_,pos,le⟩ := (seller h n).mp b
  have lim : earned f.a w t ≤ value w - w.z.paid := (ceilings h 1).2.1
  omega

end Dogma.Exchange.Batch.StageMaturity
