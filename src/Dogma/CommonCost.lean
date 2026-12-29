import Dogma.DemandCases
import Obligations.SolidaryRecourse



set_option autoImplicit false
namespace Dogma.Plural.ShareBack
open Passive

def byPerson (p : Person) : Table → Nat
  | [] => 0
  | (q,n)::xs => (if p = q then n else 0) + byPerson p xs

def others (p : Person) (xs : Table) := xs.filter (fun z => z.1 != p)

theorem portions (p : Person) (xs : Table) :
    byPerson p xs + sum (others p xs) = sum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨q,n⟩ := x
    unfold others at *
    by_cases e : p = q
    · subst q; simp [byPerson,sum,List.filter] at *; omega
    · have diff : (q != p) = true := (bne_iff_ne _ _).mpr (Ne.symm e)
      simp [byPerson,sum,List.filter,e,diff] at *; omega

theorem oneEntry (p : Person) (xs : Table)
    (h : Many.Distinct (xs.map Prod.fst)) (a : p ∈ xs.map Prod.fst) :
    (p,byPerson p xs) ∈ xs := by
  have empty (ys : Table) (e : p ∉ ys.map Prod.fst) : byPerson p ys = 0 := by
    induction ys with
    | nil => rfl
    | cons u us ih =>
      obtain ⟨q,n⟩ := u
      simp only [List.map,List.mem_cons,not_or] at e
      simp [byPerson,e.1,ih e.2]
  induction xs with
  | nil => cases a
  | cons x xs ih =>
    obtain ⟨q,n⟩ := x
    cases h with
    | cons fresh h =>
      rcases List.mem_cons.mp a with a|a
      · subst p; simp [byPerson,empty xs fresh]
      · have ne : p ≠ q := fun h => fresh (h ▸ a)
        exact List.mem_cons.mpr (Or.inr (by simpa [byPerson,ne] using ih h a))

def single (b : Debt) (z : Book) (p : Person) :=
  ready b && b.file.group.payers.member p && z.due == 0 && byPerson p z.credits == b.file.face

theorem single_iff (b : Debt) (es : List Step) (p : Person) :
    single b (process b (start b) es) p = true ↔
      Ready b ∧ p ∈ b.file.group.payers.ids ∧ b.file.face ≤ received b es ∧
      sum (others p (process b (start b) es).credits) = 0 := by
  have a := conserved b es (start b)
  have h := portions p (process b (start b) es).credits
  simp only [single,Passive.ready_iff,Bool.and_eq_true,Parties.member_iff,beq_iff_eq,and_assoc]
  simp only [start,sum] at *
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  omega

theorem free (b : Debt) (es : List Step) (p : Person) (n : Nat)
    (ok : Ready b) (mem : p ∈ b.file.group.payers.ids) :
    demand b (process b (start b) es).due [p] n = false ↔
      n = 0 ∨ b.file.face < received b es + n := by
  have k := after_payment b es p n ok mem
  rw [← Bool.not_eq_true,k];omega

theorem discharged (b : Debt) (es : List Step) (h : b.file.face ≤ received b es)
    (group : List Person) (n : Nat) :
    demand b (process b (start b) es).due group n = false := by
  rw [← Bool.not_eq_true,Passive.demand_iff,(never_more ..).2]
  intro a
  have w := a.2.2.2.2
  omega

def bill (f : File) (p : Person) (terms : Option Table) :=
  (allocation f .payers terms).map (others p)

theorem bill_iff (f : File) (p : Person) (terms : Option Table) (xs : Table) :
    bill f p terms = some xs ↔ ∃ ys, Agrees f .payers terms ys ∧
      ys.filter (fun z => z.1 != p) = xs := by
  simp only [bill,← allocation_iff]
  cases allocation f .payers terms <;> simp [others]

theorem deduct (f : File) (p : Person) (terms : Option Table) (xs : Table)
    (h : bill f p terms = some xs) (mem : p ∈ f.group.payers.ids) :
    ∃ own, amount f .payers terms p = some own ∧ own + sum xs = f.face ∧
      ∀ q n, (q,n) ∈ xs ↔ q ≠ p ∧ amount f .payers terms q = some n := by
  obtain ⟨ys,a,rfl⟩ := (bill_iff ..).mp h
  have eq := (allocation_iff ..).mpr a
  have key : ys.map Prod.fst = f.group.payers.ids := a.1.2.1
  have d : Many.Distinct (ys.map Prod.fst) := by rw [key];exact a.1.1.1
  have own := oneEntry p ys d (key.symm ▸ mem)
  refine ⟨byPerson p ys, (amount_iff ..).mpr ⟨ys,a,own⟩,(portions p ys).trans a.1.2.2,?_⟩
  intro q n
  simp [List.mem_filter,amount,eq,Option.bind,find_iff ys q n d,and_comm]

end Dogma.Plural.ShareBack
