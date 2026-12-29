import Dogma.CreditPoolTests
import Dogma.InsuranceBatchFacts



set_option autoImplicit false
namespace Dogma.Rank.Order.Pool.Share
open Cession.Policy.Insurance.Batch (Perm)

def allot (k : Person) : Rows → Nat
  | [] => 0
  | (b,a)::xs => (if b.creditor = k then a else 0) + allot k xs

def rest (k : Person) : Rows → Nat
  | [] => 0
  | (b,a)::xs => (if b.creditor = k then 0 else a) + rest k xs

theorem partition (k xs) : allot k xs + rest k xs = total xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x
    simp only [allot,rest,total]
    split <;> omega

theorem invariant {xs ys : Rows} (k) (p : Perm xs ys) :
    allot k xs = allot k ys ∧ total xs = total ys := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons x _ ih => cases x; simp [total,allot,ih.1,ih.2]
  | swap x y _ => cases x; cases y; simp [total,allot,Nat.add_left_comm]
  | trans _ _ h g => exact ⟨h.1.trans g.1,h.2.trans g.2⟩

theorem byAmount (n xs) :
    divide false n xs = true ↔ total xs = n ∧ ∀ x ∈ xs, x.2 ≤ x.1.units := by
  refine ⟨conserved _ _ _,?_⟩
  induction xs generalizing n with
  | nil => simp [divide,total]; omega
  | cons x xs ih =>
    obtain ⟨b,a⟩ := x
    rintro ⟨rfl,u⟩
    have cap : a ≤ b.units := u _ (List.mem_cons_self _ _)
    have tail : divide false (total xs) xs = true :=
      ih _ ⟨rfl,fun y m => u _ (List.mem_cons_of_mem _ m)⟩
    simp [divide,total,cap,show a+total xs-a=total xs by omega,tail]
    omega

theorem budget_iff (p : Proposal) (hq : p.queue = false) :
    budget p = true ↔ 0 < p.total ∧
       (∀ x ∈ p.rows, x.1.conduct = .doAct ∧ x.1.object = .money p.unit ∧ 0 < x.1.units) ∧
       total p.rows = p.total ∧ ∀ x ∈ p.rows, x.2 ≤ x.1.units := by
  simp [budget,hq,byAmount,claims,List.all_eq_true,and_assoc]


def majority (p : Proposal) (k : Person) :=
  !p.queue && budget p && decide (p.total < 2 * allot k p.rows)

theorem majority_iff (p k) :
    majority p k = true ↔ p.queue = false ∧ budget p = true ∧ rest k p.rows < allot k p.rows := by
  simp only [majority,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,and_assoc]
  apply and_congr_right; intro h
  apply and_congr_right; intro u
  have b := ((budget_iff p h).mp u).2.2.1
  have c := partition k p.rows
  omega

theorem reorder (p : Proposal) (k : Person) (ys) (h : Perm p.rows ys) :
    majority {p with rows := ys} k = majority p k := by
  by_cases u : p.queue = false
  · have same : budget {p with rows := ys} = budget p := by
      apply Bool.eq_iff_iff.mpr
      rw [budget_iff {p with rows := ys} u,budget_iff p u]
      simp only [← h.mem,← (invariant k h).2]
    simp only [majority,same,← (invariant k h).1]
  · have t : p.queue = true := by cases v : p.queue <;> simp_all
    simp [majority,t]

def signed (p : Proposal) (ms : Marks) (k : Person) := accepted p ms && majority p k

theorem signed_iff (p ms k) :
    signed p ms k = true ↔
      accepted p ms = true ∧ p.queue = false ∧ rest k p.rows < allot k p.rows := by
  simp only [signed,Bool.and_eq_true,majority_iff]
  apply and_congr_right; intro s
  rw [and_iff_right ((Bool.and_eq_true ..).mp s).1]

theorem named (p ms k) (s : signed p ms k = true) : (k,p) ∈ ms := by
  obtain ⟨u,_,g⟩ := (signed_iff _ _ _).mp s
  obtain ⟨_,_,_,_,_,z⟩ := (consent ..).mp u
  have existsRow (xs : Rows) (ha : 0 < allot k xs) : ∃ b ∈ xs.map Prod.fst, b.creditor = k := by
    induction xs with
    | nil => simp [allot] at ha
    | cons x xs ih =>
      obtain ⟨b,a⟩ := x
      by_cases e : b.creditor = k
      · exact ⟨b,by simp,e⟩
      · simp [allot,e] at ha
        obtain ⟨c,hc,w⟩ := ih ha
        exact ⟨c,List.mem_cons_of_mem _ hc,w⟩
  obtain ⟨b,j,rfl⟩ := existsRow p.rows (by omega)
  exact (z b j).2.2.1

namespace Cases
open Tests
def lastBank : Proposal := {shares with rows := [(pact.senior,8),(pact.junior,8),(bank3,24)]}
theorem position :
    accepted lastBank (signedBy lastBank) = true ∧
    leads shares 40 = true ∧ leads lastBank 40 = false ∧
    majority shares 40 = true ∧ majority lastBank 40 = true ∧
    signed lastBank (signedBy shares) 40 = false ∧
    signed lastBank (signedBy lastBank) 40 = true ∧
    signed shares (signedBy shares) 40 = true := by decide
theorem boundary :
    majority (offer 20 10 10) 40 = false ∧ majority (offer 21 10 9) 40 = true ∧
    majority (offer 16 12 12) 40 = false ∧ majority first 40 = false ∧
    accepted first (signedBy first) = true ∧
    majority (offer 24 8 7) 40 = false ∧ majority shares 11 = false := by decide
end Cases
end Dogma.Rank.Order.Pool.Share
