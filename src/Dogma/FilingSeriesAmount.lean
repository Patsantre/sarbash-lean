import Dogma.FilingSeries
set_option autoImplicit false
namespace Dogma.Optional.Filing.Nominal.Presentation.Series
open Alternative Time Demand


inductive Unit where | original | residual
  deriving Repr, DecidableEq

def allows (u : Unit) (f : File) (xs : List Tender) (q : Tender) :=
  Instalments.mustTake f.parts (debt f) q.offer ||
    (u == .residual && paid xs + size q == f.i.z.backup.units)

def Required (u : Unit) (f : File) (xs : List Tender) (q : Tender) :=
  Instalments.Due f.parts (debt f) q.offer ∨
    u=.residual ∧ paid xs + size q = f.i.z.backup.units

theorem allows_iff (u f xs q) : allows u f xs q=true ↔ Required u f xs q := by
  simp [allows,Required,Instalments.must_iff]

def posting (f : File) (xs : List Tender) (q : Tender) : Option Account :=
  if took f.i.a f.i.z f.i.t q then some (settle f.i.z.backup.units (paid xs+size q))
  else if q.acceptance.isNone then some (settle f.i.z.backup.units (paid xs)) else none

def Posts (f : File) (xs : List Tender) (q : Tender) (a : Account) :=
  (Taken f q ∧ a=settle f.i.z.backup.units (paid xs+size q)) ∨
  (q.acceptance=none ∧ a=settle f.i.z.backup.units (paid xs))

theorem posting_iff (f xs q a) : posting f xs q=some a ↔ Posts f xs q a := by
  have nil : q.acceptance.isNone=true ↔ q.acceptance=none := by cases q.acceptance <;> simp
  by_cases h : Taken f q
  · have ne : q.acceptance≠none := by
      obtain ⟨e,p,_⟩ := h
      rw [p]
      simp
    rw [posting,if_pos ((took_iff ..).mpr h),Posts,Option.some.injEq,eq_comm,and_iff_right h]
    simp only [ne,false_and,or_false]
  · by_cases k : q.acceptance=none
    · rw [posting,if_neg (fun j => h ((took_iff ..).mp j)),if_pos (nil.mpr k),Posts,Option.some.injEq]
      simp only [h,false_and,false_or,and_iff_right k]
      exact eq_comm
    · rw [posting,if_neg (fun j => h ((took_iff ..).mp j)),if_neg (fun i => k (nil.mp i)),Posts]
      simp [h,k]

structure Line where
  earlier : Nat
  duty : Verdict
  taken : Bool
  account : Option Account
  deriving Repr, DecidableEq

def read (u : Unit) (r : Rule) (f : File) (s : Step) (xs : List Tender)
    (q : Tender) : Option Line :=
  if fitsBook f s xs q then
    some ⟨paid xs,(right r f.i s).restrict (allows u f xs q),
      took f.i.a f.i.z f.i.t q,posting f xs q⟩
  else none

theorem available (u r f s xs q) :
    (∃ y, read u r f s xs q=some y) ↔ Book f s xs q := by
  unfold read
  rw [←book_iff]
  split <;> simp_all

theorem facts {u r f s xs q y} (h : read u r f s xs q=some y) :
    Book f s xs q ∧ y.earlier=paid xs ∧
    (y.duty=.yes ↔ Window r f.i s ∧ Required u f xs q) ∧
    (y.taken=true ↔ Taken f q) ∧ (∀ a, y.account=some a ↔ Posts f xs q a) := by
  have k := (available ..).mp ⟨y,h⟩
  have d := k.2.2.2.2.1.1.1
  rw [(nonempty k).2.2] at d
  unfold read at h
  rw [if_pos ((book_iff ..).mpr k)] at h
  cases Option.some.inj h
  refine ⟨k,rfl,?_,took_iff ..,fun _ => posting_iff ..⟩
  simp only [restrict_yes,right_iff,allows_iff,and_iff_right d]

theorem preservesCash {u r f s xs q y} (h : read u r f s xs q=some y)
    {a} (k : y.account=some a) :
    a.extra=0 ∧ a.credited+a.openAmount=f.i.z.backup.units ∧
    a.credited=y.earlier+(if y.taken then size q else 0) := by
  obtain ⟨d,j,_,t,w⟩ := facts h
  have le := d.2.2.2.2.2
  rcases (w _).mp k with ⟨p,rfl⟩|⟨p,rfl⟩
  · simp [settle,j,t.mpr p,Nat.min_eq_right le] <;> omega
  · have n : y.taken≠true := by
      intro e
      obtain ⟨v,q,_⟩ := t.mp e
      rw [p] at q
      contradiction
    simp [settle,j,n,Nat.min_eq_right (show paid xs ≤ f.i.z.backup.units by omega)] <;> omega

theorem disagreement {r f s xs q y z}
    (k : read .original r f s xs q=some y) (h : read .residual r f s xs q=some z) :
    (z.duty=.yes ∧ y.duty≠.yes) ↔ Window r f.i s ∧
      paid xs+size q=f.i.z.backup.units ∧ ¬Instalments.Due f.parts (debt f) q.offer := by
  rw [(facts h).2.2.1,Ne,(facts k).2.2.1]
  have d : Unit.original ≠ Unit.residual := by decide
  simp only [Required,d,false_and,or_false,true_and]
  exact ⟨fun ⟨⟨w,p⟩,n⟩ =>
    ⟨w,p.resolve_left (fun i => n ⟨w,i⟩),fun i => n ⟨w,i⟩⟩,
    fun ⟨w,p,n⟩ => ⟨⟨w,.inr p⟩,fun i => n i.2⟩⟩

end Dogma.Optional.Filing.Nominal.Presentation.Series
