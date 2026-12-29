import Dogma.OpenTranchesClaims

set_option autoImplicit false
namespace Dogma.Personal.Team.OpenTranches
open Book Book.Account


def opening (v : Form) (s : List Sign) (u : Moment) (force : Option Form := none) : File :=
  { v := v, signs := s, start := u, stop := u, lines := [], force := force }

theorem opening_iff (v s u force r) :
    Facts (opening v s u force) r ↔
      Current v s u force ∧ Shape v ∧ Mode v r ∧ Cession.onMoney v.header.debt = true := by
  have fair : Fair (ledger v) s u u r [] ↔ Cession.onMoney v.header.debt = true := by
    have header : (ledger v).header = v.header := by unfold ledger; split <;> rfl
    have now : u.through u = true := by simp [Moment.through_iff]
    simp [Fair, now, header, past, Trace.Admissible.nil]
  constructor
  · intro f
    exact ⟨f.current, f.shape, f.mode, fair.mp f.fair⟩
  · rintro ⟨a,b,m,k⟩
    exact ⟨a,b,m,fair.mpr k,by simp [opening,receipts,past],fun _ _ => Nat.zero_le _⟩


theorem unlimited_iff (a : Act.Terms) (s u force ask n) :
    run (opening (unlimited a) s u force) ask = some n ↔
      Current (unlimited a) s u force ∧ 0 < a.debt.units ∧ Cession.onMoney a.debt = true ∧
      ask ≠ [] ∧ (∀ i ∈ ask, i ∈ a.debt.debtor :: a.members) ∧ n = a.debt.units := by
  rw [solidary_iff (c := opening (unlimited a) s u force) rfl rfl, opening_iff, noParts]
  simp [Mode, Eligible, received, receipts, past, total, unlimited, opening, and_assoc]



theorem limit_iff {v : Form} (s u force) (lim : v.limited = true) (sil : v.change = .silent)
    {z : Part} (hz : z ∈ v.parts) (n) :
    run (opening v s u force) [z.who] = some n ↔
      Current v s u force ∧ Shape v ∧ Cession.onMoney v.header.debt = true ∧ n = z.face := by
  rw [individual_iff (c := opening v s u force) lim sil hz, opening_iff]
  simp [Mode, lim, sil, posted, opening, Allocation.amount, receipts, past, Allocation.paidOn,
    and_assoc]



theorem separate (c : File) (ask)
    (each : ∀ x ∈ c.signs, x.time.through c.start = true →
      x.what.2.header.members.length ≤ 1) : run c ask = none := by
  cases h : run c ask with
  | none => rfl
  | some n =>
    obtain ⟨_,_,f,_⟩ := (result ..).mp h
    obtain ⟨e, he, past, _, exactForm⟩ := f.current.1.2 c.v.header.debt.creditor (by simp)
    have one := each e he past
    rw [exactForm] at one
    have many := f.current.1.1.2.2.1
    change c.v.header.members.length ≤ 1 at one
    omega

def legacy (c : File) (ask : List Person) :=
  Allocation.run c.v c.signs c.start c.stop ask c.lines c.force c.sheet

theorem oldAgreement (v s u) : united v s u = true ↔ proper v = true ∧ Consent v s u := by
  simp only [united, ← signed_iff, signed, Bool.and_eq_true, and_assoc]

private theorem count (xs : List Part) (positive : ∀ z ∈ xs, 0 < z.face) :
    xs.length ≤ sum Part.face xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    obtain ⟨p, q⟩ := List.forall_mem_cons.mp positive
    rw [List.length_cons, sum, Nat.add_comm z.face]
    exact Nat.add_le_add (ih q) p

theorem oldBound {v s u} (h : united v s u = true) :
    sum Part.face v.parts = v.header.debt.units ∧
    v.header.members.length ≤ v.header.debt.units := by
  obtain ⟨names, pos, total, _⟩ := (united_iff ..).mp h
  refine ⟨total, ?_⟩
  simpa [names, total] using
    (show (v.parts.map Part.who).length ≤ sum Part.face v.parts by
      rw [List.length_map]
      exact count _ pos)

theorem oldBlocked (c : File) (ask)
    (bad : sum Part.face c.v.parts ≠ c.v.header.debt.units ∨
      c.v.header.debt.units < c.v.header.members.length) :
    united c.v c.signs c.start = false ∧ legacy c ask = none := by
  have no : united c.v c.signs c.start = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨a,b⟩ := oldBound h
    omega
  refine ⟨no, ?_⟩
  unfold legacy
  cases h : Allocation.run c.v c.signs c.start c.stop ask c.lines c.force c.sheet with
  | none => rfl
  | some n =>
    obtain ⟨_,can,_,_⟩ := (Allocation.result ..).mp h
    exact (Bool.noConfusion (no.symm.trans can.1))

private theorem toOld {v s u f} (p : proper v = true) (h : Current v s u f) :
    Edition.Current v s u f := by
  refine ⟨(oldAgreement ..).mpr ⟨p,h.1⟩, ?_⟩
  cases f with
  | some w => exact h.2
  | none => exact fun w key yes => h.2 w key ((oldAgreement ..).mp yes).2



theorem legacy_iff (c : File) (p : proper c.v = true) (ask n) :
    run c ask = some n ↔ Current c.v c.signs c.start c.force ∧ legacy c ask = some n := by
  have full : sum Part.face c.v.parts = c.v.header.debt.units := by
    exact (beq_iff_eq ..).mp ((Bool.and_eq_true ..).mp p).2
  have eq : ledger c.v = c.v := if_pos full
  rw [capacity_iff, legacy, Allocation.result]
  constructor
  · rintro ⟨r,⟨a,_,m,f,k,b⟩,⟨ne,valid⟩,v⟩
    rw [eq] at f k b v
    have old := toOld p a
    exact ⟨a,r,⟨old.1,(mode_iff ..).mpr m,ne,valid,b⟩,⟨old,f,k⟩,v⟩
  · rintro ⟨a,r,⟨unit,m,ne,valid,b⟩,⟨_,f,k⟩,v⟩
    obtain ⟨names,pos,_,given,_⟩ := (united_iff ..).mp unit
    have low := given.2.2.1
    have high := (oldBound unit).2
    have sh : Shape c.v := ⟨by omega, Nat.le_of_eq full, .inr names, fun _ => pos⟩
    refine ⟨r, ⟨a,sh,(mode_iff ..).mp m,?_,?_,?_⟩,⟨ne,valid⟩,?_⟩ <;> rw [eq]
    · exact f
    · exact k
    · exact b
    · exact v

theorem unchanged (c : File) (p : proper c.v = true)
    (a : Current c.v c.signs c.start c.force) (ask) : run c ask = legacy c ask := by
  cases e : legacy c ask with
  | some n => exact (legacy_iff c p ask n).mpr ⟨a,e⟩
  | none =>
    cases h : run c ask with
    | none => rfl
    | some n =>
      have k := ((legacy_iff c p ask n).mp h).2
      rw [e] at k
      cases k

end Dogma.Personal.Team.OpenTranches
