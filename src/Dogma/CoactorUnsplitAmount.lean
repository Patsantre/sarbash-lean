import Dogma.CoactorUnsplit
set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.Priority.Notice.Unsplit



def books (f : File) (t : Moment) :=
  Whole.History f.a.book (f.signs.map extract) f.due t f.bank ∧
    collected f t ≤ f.a.book.header.debt.units

def openDebt (f : File) (t : Moment) :=
  Whole.run f.a.book (f.signs.map extract) f.due t [f.a.last] f.bank none

theorem remaining {f d b} (h : seen f d=some b) (m) :
    openDebt f d.time=some m ↔ books f d.time ∧ m+collected f d.time=f.a.book.header.debt.units := by
  obtain ⟨_,c,_⟩ := (seen_iff ..).mp h
  have r : Agreed f := c.1
  have g : Whole.Selection f.a.book [f.a.last] := by
    refine ⟨by simp,?_⟩
    intro i hi
    have hi' : i=f.a.last := by simpa using hi
    subst i
    exact List.mem_cons_of_mem _ r.2.1
  rw [openDebt,Whole.result]
  change _ ∧ _ ∧ _ ∧ _ ∧ m+collected f d.time=f.a.book.header.debt.units ↔ _
  constructor
  · rintro ⟨_,_,z,_,p⟩
    exact ⟨⟨z,by omega⟩,p⟩
  · rintro ⟨⟨z,_⟩,p⟩
    exact ⟨c.2.2.1,r.1,z,g,p⟩

def amount (f : File) (d : Letter) : Option Nat := do
  let yes ← seen f d
  let n ← openDebt f d.time
  return reach f.route f.reply .secondAfterFirst yes n f.a.book.header.debt.units f.direct

theorem computed (f d k) : amount f d=some k ↔
    ∃ b m, seen f d=some b ∧ openDebt f d.time=some m ∧
      reach f.route f.reply .secondAfterFirst b m f.a.book.header.debt.units f.direct=k := by
  cases a : seen f d <;> cases z : openDebt f d.time <;> simp [amount,a,z]

theorem within {f d k} (h : amount f d=some k) (n : Nat) (pos : 0<n) :
    n≤k ↔ First f d.time ∧ Room f d.time n := by
  obtain ⟨b,m,p,q,rfl⟩ := (computed ..).mp h
  have eq := ((remaining p m).mp q).2
  rw [stages _ _ _ _ _ _ _ _ pos]
  rw [or_iff_right (by decide : Band.secondAfterFirst ≠ .simultaneous),((seen_iff ..).mp p).2.2]
  unfold Room
  apply and_congr_right
  intro _
  have cap : (n≤f.a.book.header.debt.units ∧ n≤m) ↔
      n + collected f d.time ≤ f.a.book.header.debt.units := by omega
  have sub : n+f.direct≤m ↔ n+f.direct+collected f d.time ≤ f.a.book.header.debt.units := by omega
  rw [← and_assoc,cap,sub]



theorem maximum (f d k) : amount f d=some k ↔
    Recorded f d ∧ Basis (before f d.time) d.time ∧ books f d.time ∧
    ∀ n : Nat, 0<n → (n≤k ↔ First f d.time ∧ Room f d.time n) := by
  constructor
  · intro h
    obtain ⟨b,m,p,q,_⟩ := (computed ..).mp h
    obtain ⟨a,c,_⟩ := (seen_iff ..).mp p
    exact ⟨a,c,((remaining p m).mp q).1,within h⟩
  · rintro ⟨a,c,z,s⟩
    have p := (seen_iff f d (cleared f d.time)).mpr ⟨a,c,cleared_iff ..⟩
    have q := (remaining p (f.a.book.header.debt.units-collected f d.time)).mpr
      ⟨z,Nat.sub_add_cancel z.2⟩
    obtain ⟨l,h⟩ : ∃ l, amount f d=some l := ⟨_,(computed ..).mpr ⟨_,_,p,q,rfl⟩⟩
    have eq : l=k := by
      have both (n) (pos : 0<n) : n≤l ↔ n≤k := (within h n pos).trans (s n pos).symm
      have hl := both l
      have hk := both k
      omega
    exact eq ▸ h

end Dogma.Personal.Team.Book.Account.Priority.Notice.Unsplit
