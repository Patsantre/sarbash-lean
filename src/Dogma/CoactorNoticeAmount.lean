import Dogma.CoactorNotice



set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.Priority.Notice

def balance (f : File) (t : Moment) (b : Allocation.Sheet) :=
  Allocation.run f.a.book (f.signs.map extract) f.due t [f.a.last] f.bank none b

def collected (f : File) (t : Moment) := total (fun _ => true) (receipts f.bank t)

def Ledger (f : File) (t : Moment) (b : Allocation.Sheet) : Prop :=
  let v := f.a.book
  let s := f.signs.map extract
  CanAsk v s f.due .all [f.a.last] (Allocation.amount b f.bank t) ∧
    Allocation.Booked v s f.due t .all f.bank none b

theorem balance_iff (f t b m) (a : Agreed f) :
    balance f t b=some m ↔ Ledger f t b ∧ m+collected f t=f.a.book.header.debt.units := by
  constructor
  · intro h
    have eq := Allocation.fully h (.inl a.1)
    obtain ⟨r,k,z,_⟩ := (Allocation.result ..).mp h
    have e : r=.all := Option.some.inj (k.2.1.symm.trans a.1)
    subst r
    exact ⟨⟨k,z⟩,eq⟩
  · rintro ⟨⟨k,z⟩,e⟩
    have h := (Allocation.result ..).mpr ⟨.all,k,z,rfl⟩
    have same := Nat.add_right_cancel ((Allocation.fully h (.inl a.1)).trans e.symm)
    exact same ▸ h



def quote (f : File) (t : Moment) (b : Allocation.Sheet) : Option Nat :=
  if check f t then
    (balance f t b).map fun m =>
      reach f.route f.reply .secondAfterFirst (cleared f t) m f.a.book.header.debt.units f.direct
  else none

def MayApproach (f : File) (t : Moment) (b : Allocation.Sheet) (n : Nat) : Prop :=
  0<n ∧ ∃ k, quote f t b=some k ∧ n≤k



def Room (f : File) (t : Moment) (n : Nat) : Prop :=
  n+collected f t ≤ f.a.book.header.debt.units ∧
  (f.route=.regular ∨ ((f.reply=.refused ∨ f.reply=.reasonableTimeExpired) ∧
    n+f.direct+collected f t ≤ f.a.book.header.debt.units))

theorem computed (f t b k) : quote f t b=some k ↔
    Checked f t ∧ ∃ m, balance f t b=some m ∧
      reach f.route f.reply .secondAfterFirst (cleared f t) m
        f.a.book.header.debt.units f.direct=k := by
  unfold quote
  rw [← check_iff]
  split
  · rename_i g
    cases balance f t b <;> simp [g]
  · rename_i g
    simp [g]

theorem defined_iff (f t b) :
    (∃ k, quote f t b=some k) ↔ Checked f t ∧ Ledger f t b := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨c,m,p,_⟩ := (computed ..).mp h
    exact ⟨c,((balance_iff _ _ _ _ c.1).mp p).1⟩
  · rintro ⟨c,k,z⟩
    exact ⟨_,(computed ..).mpr ⟨c,_,(Allocation.result ..).mpr ⟨.all,k,z,rfl⟩,rfl⟩⟩

theorem within (f t b k) (h : quote f t b=some k) (n : Nat) (pos : 0<n) :
    n≤k ↔ First f t ∧ Room f t n := by
  obtain ⟨c,m,p,rfl⟩ := (computed ..).mp h
  have eq := ((balance_iff _ _ _ _ c.1).mp p).2
  rw [stages _ _ _ _ _ _ _ _ pos]
  rw [or_iff_right (by decide : Band.secondAfterFirst ≠ .simultaneous), cleared_iff]
  unfold Room
  apply and_congr_right
  intro _
  have cap : (n≤f.a.book.header.debt.units ∧ n≤m) ↔ n + collected f t ≤ f.a.book.header.debt.units := by omega
  have sub : n+f.direct≤m ↔ n+f.direct+collected f t ≤ f.a.book.header.debt.units := by omega
  rw [← and_assoc, cap, sub]


theorem quote_iff (f t b k) : quote f t b=some k ↔
    Checked f t ∧ Ledger f t b ∧ ∀ n : Nat, 0<n → (n≤k ↔ First f t ∧ Room f t n) := by
  constructor
  · intro h
    obtain ⟨c,z⟩ := (defined_iff ..).mp ⟨k,h⟩
    exact ⟨c,z,within _ _ _ _ h⟩
  · rintro ⟨c,z,h⟩
    obtain ⟨l,p⟩ := (defined_iff ..).mpr ⟨c,z⟩
    have eq : l=k := by
      have same (n : Nat) (a : 0<n) : n≤l ↔ n≤k := (within _ _ _ _ p n a).trans (h n a).symm
      have hl := same l
      have hk := same k
      omega
    exact eq ▸ p

theorem approach_iff (f t b n) : MayApproach f t b n ↔
    0<n ∧ Checked f t ∧ Ledger f t b ∧ First f t ∧ Room f t n := by
  constructor
  · rintro ⟨pos,k,p,q⟩
    obtain ⟨c,z,h⟩ := (quote_iff ..).mp p
    exact ⟨pos,c,z,(h n pos).mp q⟩
  · rintro ⟨pos,c,z,h⟩
    obtain ⟨k,p⟩ := (defined_iff ..).mpr ⟨c,z⟩
    exact ⟨pos,k,p,(within _ _ _ _ p n pos).mpr h⟩

theorem by_plan (f t b n) : MayApproach f t b n ↔
    0<n ∧ (∃ p, plan f t=some p ∧ p.required=[]) ∧ Ledger f t b ∧ Room f t n := by
  rw [approach_iff]
  constructor
  · rintro ⟨pos,c,z,h,r⟩
    exact ⟨pos,⟨_,(plan_iff ..).mpr ⟨c,rfl⟩,(complete_iff ..).mpr h⟩,z,r⟩
  · rintro ⟨pos,⟨p,e,k⟩,z,r⟩
    obtain ⟨c,rfl⟩ := (plan_iff ..).mp e
    exact ⟨pos,c,z,(complete_iff ..).mp k,r⟩



theorem zero_iff (f t b) : quote f t b=some 0 ↔
    Checked f t ∧ Ledger f t b ∧ (Missed f t ∨ ¬ Room f t 1) := by
  rw [missed_iff]
  constructor
  · intro h
    obtain ⟨c,z,w⟩ := (quote_iff ..).mp h
    refine ⟨c,z,?_⟩
    by_cases a : cleared f t=true
    · exact .inr (fun r => Nat.not_succ_le_zero 0 ((w 1 (by decide)).mpr
        ⟨(cleared_iff ..).mp a,r⟩))
    · exact .inl (mt (cleared_iff ..).mpr a)
  · rintro ⟨c,z,g⟩
    obtain ⟨k,p⟩ := (defined_iff ..).mpr ⟨c,z⟩
    have no : ¬ 1≤k := by
      intro h
      obtain ⟨a,r⟩ := (within _ _ _ _ p 1 (by decide)).mp h
      exact (g.resolve_left (fun x => x a)) r
    have e : k=0 := by omega
    exact e ▸ p

theorem skipped (f t b) (c : Checked f t) (z : Ledger f t b) (no : ¬ First f t) :
    quote f t b=some 0 := by
  apply (quote_iff ..).mpr
  exact ⟨c,z,fun n pos => by simp [no,Nat.ne_of_gt pos]⟩

theorem missing_one {f : File} {t b} (c : Checked f t) (z : Ledger f t b)
    (all : f.a.rule=.all) {i} (named : i ∈ f.a.front) (no : ¬ Prior f t i) :
    quote f t b=some 0 := by
  apply skipped _ _ _ c z
  intro h
  simp only [First, all] at h
  exact no (h i named)

end Dogma.Personal.Team.Book.Account.Priority.Notice
