import Dogma.MixedClosing




set_option autoImplicit false
namespace Dogma.Windup.MixedClosing
open Disposal

def residue (p : Inventory) : Inventory :=
  {p with
    file := monetary p.file
    lots := p.lots.filter fun v => decide (v.id ∉ sent (payments p.file))}

def checkAll (p : Inventory) (xs : List Act) : Bool :=
  inspect p.file && Many.distinct (ids p) &&
  (p.lots.all fun v => v.owner == p.file.entry.entity && v.title == .yes && v.free == .yes) &&
  ((sent (payments p.file)).all fun i => decide (i ∈ ids p)) &&
  Many.distinct ((journal p.file ++ xs).map Item.uid) &&
  Many.distinct ((journal p.file ++ xs).map Item.time) &&
  (p.grants.all fun g => decide ((g.deal,g.key) ∉ debts p.file)) &&
  xs.all fun x => timely p.file x.time && decide ((x.deal,x.what.forKey) ∉ debts p.file)

def Across (p : Inventory) (xs : List Act) : Prop :=
  Combined p.file ∧ Many.Distinct (ids p) ∧
  (∀ v ∈ p.lots, v.owner = p.file.entry.entity ∧ v.title = .yes ∧ v.free = .yes) ∧
  (∀ i ∈ sent (payments p.file), i ∈ ids p) ∧
  Many.Distinct ((journal p.file ++ xs).map Item.uid) ∧
  Many.Distinct ((journal p.file ++ xs).map Item.time) ∧
  (∀ g ∈ p.grants, (g.deal,g.key) ∉ debts p.file) ∧
  ∀ x ∈ xs, Window p.file x.time ∧ (x.deal,x.what.forKey) ∉ debts p.file

theorem checkAll_iff (p xs) : checkAll p xs = true ↔ Across p xs := by
  simp only [checkAll,Across,Bool.and_eq_true,inspect_iff,Many.distinct_iff,
    List.all_eq_true,decide_eq_true_eq,beq_iff_eq,timely_iff,and_assoc]

def distribute (p : Inventory) (xs : List Act) : Option (Nat × List Key) :=
  if checkAll p xs then Disposal.distribute (residue p) xs else none


def Facts (p : Inventory) (xs : List Act) :=
  Across p xs ∧ History (residue p) xs

theorem Facts.checked {p xs} (h : Facts p xs) : Checked p.file :=
  ⟨h.1.1,h.2.1.1.1⟩

theorem remaining_eq (p : Inventory) (xs : List Act) :
    remaining (residue p) xs = remaining p (payments p.file ++ xs) := by
  simp only [remaining,residue,ids,sent_append]
  induction p.lots with
  | nil => rfl
  | cons v vs ih =>
    by_cases c : v.id ∈ sent (payments p.file) <;> by_cases d : v.id ∈ sent xs <;>
      (simp [List.filter,Joint.append,c,d] at ih ⊢; exact ih)

theorem residue_iff (p : Inventory) (i : Key) :
    i ∈ ids (residue p) ↔ i ∈ ids p ∧ i ∉ sent (payments p.file) := by
  simp only [ids,residue,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨v,⟨m,k⟩,rfl⟩
    exact ⟨⟨v,m,rfl⟩,k⟩
  · rintro ⟨⟨v,m,rfl⟩,k⟩
    exact ⟨v,⟨m,k⟩,rfl⟩

theorem bridge (p xs n ks) :
    distribute p xs = some (n,ks) ↔
      Across p xs ∧ Disposal.distribute (residue p) xs = some (n,ks) := by
  unfold distribute
  rw [←checkAll_iff]
  split <;> simp_all



theorem distribute_iff (p xs n ks) :
    distribute p xs = some (n,ks) ↔ Facts p xs ∧
      spent (payments p.file) + capital p.file + spent xs + n = p.file.cash ∧
      ks = remaining p (payments p.file ++ xs) := by
  rw [bridge,Disposal.distribute_iff,remaining_eq,← and_assoc]
  change Facts p xs ∧ cost (monetary p.file) + spent xs + n = p.file.cash ∧ _ ↔ _
  apply and_congr_right
  intro h
  rw [h.checked.cashCost]

def Applicable (p : Inventory) (xs : List Act) :=
  Facts p xs ∧ spent (payments p.file) + capital p.file + spent xs ≤ p.file.cash

theorem applicable_iff (p xs) :
    Applicable p xs ↔ ∃ n ks, distribute p xs = some (n,ks) := by
  constructor
  · rintro ⟨h,le⟩
    exact ⟨p.file.cash - (spent (payments p.file) + capital p.file + spent xs),_,
      (distribute_iff ..).mpr ⟨h,Nat.add_sub_of_le le,rfl⟩⟩
  · rintro ⟨n,ks,w⟩
    obtain ⟨h,eq,_⟩ := (distribute_iff ..).mp w
    exact ⟨h,by omega⟩

variable {p : Inventory} {xs : List Act} {n : Nat} {ks : List Key}

theorem balance (ok : distribute p xs = some (n,ks)) :
    close p.file = some (0,spent xs + n) ∧
    spent (payments p.file) + capital p.file + spent xs + n = p.file.cash := by
  obtain ⟨a,d⟩ := (bridge ..).mp ok
  have pay := (Disposal.cashBalance d).1
  exact ⟨by rw [close,if_pos ((inspect_iff ..).mpr a.1)]; exact pay,
    ((distribute_iff ..).mp ok).2.1⟩

theorem noSurplus {r m} (h : close p.file = some (r,m)) (pos : 0 < r) :
    distribute p xs = none := by
  cases e : distribute p xs with
  | none => rfl
  | some z =>
    obtain ⟨a,b⟩ := z
    have g := (balance e).1
    rw [h] at g
    exact False.elim ((Nat.ne_of_gt pos) (Prod.mk.inj (Option.some.inj g)).1)


theorem creditors (ok : distribute p xs = some (n,ks)) {q} (m : q ∈ p.file.claims) :
    Received q.obligation q.entry.when q.settled q.obligation.units ∧
    decideCase q p.file.c p.file.s (.noException .debtor p.file.noOther) =
      some ⟨.settled,none,0⟩ ∧
    ∀ x ∈ xs, ∀ d ∈ q.settled, d.time.earlier x.time = true ∧ d.uid ≠ x.uid := by
  have a := ((bridge ..).mp ok).1
  obtain ⟨v,each,_⟩ := (beforeIssue ..).mp (balance ok).1
  have paid := each q m
  obtain ⟨_,_,w,_⟩ := v.each m
  have amt : (atClose q).openAmount = 0 := by
    simp [atClose,Dogma.balance,settle,(received_iff ..).mpr paid]
  rw [amt] at w
  refine ⟨paid,(ordinaryCase ..).mpr ⟨0,w,rfl⟩,?_⟩
  intro x u d t
  have book : q ∈ books p.file := Joint.append.mpr (.inl m)
  have page : d ∈ journal p.file :=
    Joint.append.mpr (.inl (Joint.collect.mpr ⟨q,book,t⟩))
  have uid := a.2.2.2.2.1
  rw [List.map_append] at uid
  exact ⟨(a.2.2.2.2.2.2.2 x u).1.2.1 q book d t,fun eq =>
    disjoint uid (List.mem_map.mpr ⟨d,page,eq⟩) (List.mem_map.mpr ⟨x,u,rfl⟩)⟩

theorem stock_iff (ok : distribute p xs = some (n,ks)) (i : Key) :
    i ∈ ks ↔ i ∈ ids p ∧ (¬ ∃ d ∈ payments p.file, d.what.object = .thing i) ∧
      (¬ ∃ x ∈ xs, x.what.object = .thing i) := by
  rw [((distribute_iff ..).mp ok).2.2]
  simp only [remaining,List.mem_filter,decide_eq_true_eq,sent_append,Joint.append,
    not_or,sent_iff]

theorem unavailable (ok : distribute p xs = some (n,ks)) {i : Key}
    (out : i ∈ sent (payments p.file)) :
    i ∈ ids p ∧ i ∉ ks ∧ i ∉ sent xs ∧ ∀ g ∈ p.grants, g.item ≠ i := by
  obtain ⟨a,d⟩ := (bridge ..).mp ok
  have no : i ∉ ids (residue p) := fun m => ((residue_iff ..).mp m).2 out
  have av := ((Disposal.distribute_iff ..).mp d).1.1
  refine ⟨a.2.2.2.1 i out,fun m => no ((Disposal.stock_iff d i).mp m).1,?_,?_⟩
  · intro used
    obtain ⟨x,m,o⟩ := (sent_iff ..).mp used
    have hand := (delivery_iff d i x.what.recipient).mpr ⟨x,m,o,rfl⟩
    obtain ⟨_,v,u,k,_⟩ := owned _ _ _ _ hand
    exact no (List.mem_map.mpr ⟨v,u,k⟩)
  · intro g m eq
    apply no
    rw [←eq]
    exact (av.2.2.2.2.2 g m).2.2.2.1

theorem noReissue (ok : distribute p xs = some (n,ks)) {q : Book} {i : Key}
    (m : q ∈ p.file.claims) (o : q.obligation.object = .thing i) :
    i ∉ ks ∧ (∀ x ∈ xs, x.what.object ≠ .thing i) ∧ ∀ g ∈ p.grants, g.item ≠ i := by
  have out := (settledThing (balance ok).1 m o).2.2.2.2
  obtain ⟨_,a,b,c⟩ := unavailable ok out
  exact ⟨a,fun x u k => b ((sent_iff ..).mpr ⟨x,u,k⟩),c⟩

private theorem oldAcross (h : History p xs) : Across p xs := by
  obtain ⟨a,_,u,t,_,proper⟩ := h
  have v := a.1.1
  have noneOut := (oldFacts v).2
  refine ⟨oldCombined v,a.2.2.1,a.2.2.2.1,by simp [noneOut],u,t,
    fun g m => (a.2.2.2.2.2 g m).2.2.2.2.2.2,?_⟩
  intro x m
  obtain ⟨w,c⟩ := proper x m
  refine ⟨w,?_⟩
  rcases c with money|⟨_,_,⟨_,_,g,k,_,rfl⟩,b⟩
  · exact money.2.2.2.2.2
  · rw [b.1,b.2.1]
    exact (a.2.2.2.2.2 g k).2.2.2.2.2.2

private theorem sameResidue (v : Verified p.file) : residue p = p := by
  obtain ⟨dom,out⟩ := oldFacts v
  have keep (ls : List Lot) : (ls.filter fun _ => true) = ls := by
    induction ls with
    | nil => rfl
    | cons v vs ih => simp [List.filter,ih]
  simp [residue,projection dom,out,keep]



theorem oldDistribute (domain : OldDomain p.file) :
    distribute p xs = Disposal.distribute p xs := by
  have eq (n ks) : distribute p xs = some (n,ks) ↔
      Disposal.distribute p xs = some (n,ks) := by
    rw [bridge]
    constructor
    · rintro ⟨_,e⟩
      have v : Verified (monetary p.file) := ((Disposal.distribute_iff ..).mp e).1.1.1.1
      rw [projection domain] at v
      rw [sameResidue v] at e
      exact e
    · intro e
      have h := ((Disposal.distribute_iff ..).mp e).1
      rw [sameResidue h.1.1.1]
      exact ⟨oldAcross h,e⟩
  cases e : distribute p xs with
  | some z => exact ((eq z.1 z.2).mp e).symm
  | none =>
    cases k : Disposal.distribute p xs with
    | none => rfl
    | some z => exact e.symm.trans ((eq z.1 z.2).mpr k)

theorem preserve (h : Disposal.distribute p xs = some (n,ks)) :
    distribute p xs = some (n,ks) := by
  rw [oldDistribute (oldFacts ((Disposal.distribute_iff ..).mp h).1.1.1.1).1,h]

end Dogma.Windup.MixedClosing
