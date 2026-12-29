import Dogma.CashDesignation





set_option autoImplicit false
namespace Dogma.Personal.Cash.PartialDestination
open Destination Designation



structure Input where
  cover : Promise.Cover
  balance : Promise.DebtBalance
  cash : Payment
  debts : List Entry
  anchor : Entry
  otherSecurity : Evidence
  exception : Evidence

def covered (i : Input) : Nat :=
  Promise.amount (Promise.prepare i.cover i.balance i.cash.whenPaid) i.balance.due

theorem limit_eq (i : Input) :
    covered i = min i.balance.due
      ((i.cover.guaranty.totalPaymentLimit.map (· - i.cover.spent)).getD i.balance.due) := rfl

theorem cap_le (i : Input) : covered i ≤ i.balance.due := Nat.min_le_left ..



def check (i : Input) : Bool :=
  i.otherSecurity == .no && i.exception == .no &&
  i.debts.filter Entry.secured == [i.anchor] && i.debts.any (fun u => !u.secured) &&
  i.anchor.bond == i.balance.file.debt && i.anchor.born == i.balance.file.born.day &&
  i.balance.component == .principal && i.balance.due == i.anchor.bond.units &&
  separate i.cover i.debts && attaches i.cover i.balance i.cash.whenPaid &&
  decide (0 < covered i) && enoughToAsk i.cash i.debts



structure Facts (i : Input) : Prop where
  exclusive : i.otherSecurity = .no
  ordinary : i.exception = .no
  sole : i.debts.filter Entry.secured = [i.anchor]
  another : ∃ e ∈ i.debts, e.secured = false
  identified : i.anchor.bond = i.balance.file.debt
  birth : i.anchor.born = i.balance.file.born.day
  capital : i.balance.component = .principal
  size : i.balance.due = i.anchor.bond.units
  apart : ∀ u ∈ i.debts, u.bond.key ≠ i.cover.guaranty.id ∧
    (u.secured = false → possible i.cover u.bond = false)
  attached : attaches i.cover i.balance i.cash.whenPaid = true
  positive : 0 < covered i
  pool : Pool i.cash i.debts
  paid : 0 < i.cash.units
  insufficient : i.cash.units < principal i.debts

theorem apart_iff (i : Input) :
    separate i.cover i.debts = true ↔ ∀ u ∈ i.debts,
      u.bond.key ≠ i.cover.guaranty.id ∧ (u.secured = false → possible i.cover u.bond = false) := by
  simp only [separate,List.all_eq_true,Bool.and_eq_true,bne_iff_ne]
  apply forall_congr'
  intro u
  cases u.secured <;> simp

theorem check_iff (i : Input) : check i = true ↔ Facts i := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,Bool.not_eq_true',
    apart_iff,decide_eq_true_eq,applies_iff,and_assoc]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,j,k,l,m,n,o⟩
    exact ⟨a,b,c,d,e,f,g,h,j,k,l,m,n,o⟩
  · rintro ⟨a,b,c,d,e,f,g,h,j,k,l,m,n,o⟩
    exact ⟨a,b,c,d,e,f,g,h,j,k,l,m,n,o⟩

variable {i : Input}

theorem Facts.short (h : Facts i) : enoughToAsk i.cash i.debts = true :=
  (applies_iff ..).mpr ⟨h.pool,h.paid,h.insufficient⟩

theorem Facts.member (h : Facts i) : i.anchor ∈ i.debts ∧ i.anchor.secured = true :=
  List.mem_filter.mp (by rw [h.sole]; simp)

theorem Facts.identical (h : Facts i) : i.balance.principal = i.anchor.bond :=
  ((attachment ..).mp h.attached).2.2.2.2.2.1.trans h.identified.symm

theorem Facts.only (h : Facts i) {u : Entry} (m : u ∈ i.debts) :
    u.secured = true ↔ u = i.anchor := by
  constructor
  · intro s
    have w : u ∈ i.debts.filter Entry.secured := List.mem_filter.mpr ⟨m,s⟩
    simpa [h.sole] using w
  · rintro rfl
    exact h.member.2



theorem free_iff (h : Facts i) (u : Entry) :
    u ∈ front i.debts ↔ u ∈ i.debts ∧ u.bond.key ≠ i.anchor.bond.key := by
  obtain ⟨v,m,n⟩ := h.another
  rw [front_iff,Preferred]
  refine and_congr_right fun mem => ?_
  constructor
  · intro g k
    have e := h.pool.2.2.1.key mem h.member.1 k
    exact Bool.noConfusion (n.symm.trans (g ((h.only mem).mpr e) v m))
  · intro k s
    exact (k (congrArg (fun a : Entry => a.bond.key) ((h.only mem).mp s))).elim

theorem outside (h : Facts i) {u : Entry} (m : u ∈ front i.debts)
    (y : Promise.DebtBalance) (eq : y.file.debt = u.bond) (t : Moment) :
    attaches i.cover y t = false ∧ Promise.recover i.cover y t = none := by
  obtain ⟨mem,k⟩ := (free_iff h u).mp m
  have g : u.secured = false := Bool.eq_false_iff.mpr fun s =>
    k (congrArg (fun a : Entry => a.bond.key) ((h.only mem).mp s))
  have no := (h.apart u mem).2 g
  have off : attaches i.cover y t = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have bad := necessary _ _ _ yes
    simp [eq,no] at bad
  refine ⟨off,?_⟩
  cases e : Promise.recover i.cover y t with
  | none => rfl
  | some r => have bad := actionNeeds _ _ _ _ e; simp [off] at bad


theorem old_iff (h : Facts i) :
    one i.cover i.balance i.cash i.debts i.anchor = true ↔ covered i = i.balance.due := by
  rw [basis]
  constructor
  · intro w
    exact w.2.2.2.2.2.2.2.2.2.2
  · intro w
    exact ⟨h.sole,h.another,h.identified,h.birth,h.identical,h.capital,h.size,
      (apart_iff i).mpr h.apart,h.attached,w ▸ h.positive,w⟩

theorem old_none_iff (h : Facts i) (s : Signal) :
    pick i.cover i.balance i.cash i.debts i.anchor s = none ↔ covered i < i.balance.due := by
  have le := cap_le i
  simp only [pick,old_iff h]
  split <;> simp <;> omega

theorem old_full_iff (h : Facts i) (s : Signal) (v : Selection) :
    pick i.cover i.balance i.cash i.debts i.anchor s = some v ↔
      covered i = i.balance.due ∧ select rule i.cash i.debts s usual = v := by
  simp only [pick,old_iff h]
  split <;> simp_all



theorem extends_old (i : Input) (ex : i.otherSecurity = .no) (ord : i.exception = .no)
    (small : enoughToAsk i.cash i.debts = true)
    (old : one i.cover i.balance i.cash i.debts i.anchor = true) :
    Facts i ∧ covered i = i.balance.due := by
  obtain ⟨a,b,c,d,_,e,f,g,k,n,w⟩ := (basis ..).mp old
  obtain ⟨u,v,z⟩ := (applies_iff ..).mp small
  exact ⟨⟨ex,ord,a,b,c,d,e,f,(apart_iff i).mp g,k,show 0 < covered i from
    Nat.lt_of_lt_of_eq n w.symm,u,v,z⟩,w⟩

end Dogma.Personal.Cash.PartialDestination
