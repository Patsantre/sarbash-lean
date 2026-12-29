import Dogma.TariffSequence





set_option autoImplicit false
namespace Dogma.Cession.TariffSequence
open Bank Bank.Price TransferTariff

def charge (h : Story) := h.buyer.invoice.charged
def billed (f : File) := fees f.first + total charge (tail f)
def baseline (f : File) := single f.first
def repaid (t : Moment) (h : Story) := received h t
def receipts (f : File) (t : Moment) := total (repaid t) (steps f)



theorem count_once {f t} (ok : Valid f t) :
    Many.Distinct (keys f t) ∧
    receipts f t = (deposits f t).foldr (fun e n => e.what.units + n) 0 ∧
    receipts f t = total (fun h =>
      paidBy h.x.m.old (byDate h.refunds t) + paidBy h.x.m.next (byDate h.refunds t)) (steps f) := by
  refine ⟨ok.2.2.2.1, ?_, total_eq _ _ _ (fun h m => ?_)⟩
  · have add (xs ys : History) :
        (xs ++ ys).foldr (fun e n => e.what.units + n) 0 =
        xs.foldr (fun e n => e.what.units + n) 0 + ys.foldr (fun e n => e.what.units + n) 0 := by
      induction xs with
      | nil => simp
      | cons x xs ih => rw [List.cons_append, List.foldr, List.foldr, ih, Nat.add_assoc]
    unfold receipts deposits
    generalize steps f = xs
    induction xs with
    | nil => rfl
    | cons h hs ih =>
      rw [total, List.cons_bind, add, ih]
      rfl
  · obtain ⟨_,_,_,_,_,_,r⟩ := lines ok h m
    exact (TransferTariff.once (every_title ok.1.1 h m) r).symm


def allowance (f : File) := baseline f - fees f.first
def marginal (v : Cost.Reading) (b : Nat) (h : Story) :=
  if eligible h.buyer.invoice v then charge h - b else 0

def increments (v : Cost.Reading) (b : Nat) : List Story → Nat
  | [] => 0
  | h :: hs => marginal v b h + increments v (b - charge h) hs

def AllEligible (v : Cost.Reading) (b : Nat) : List Story → Prop
  | [] => True
  | h :: hs => (b < charge h → TransferTariff.Qualifies h.buyer.invoice v) ∧
      AllEligible v (b - charge h) hs

theorem increments_iff (v b hs) :
    increments v b hs ≤ total charge hs - b ∧
    (increments v b hs = total charge hs - b ↔ AllEligible v b hs) := by
  induction hs generalizing b with
  | nil => simp [increments, total, AllEligible]
  | cons h hs ih =>
    obtain ⟨bound, eq⟩ := ih (b - charge h)
    rw [increments, total, AllEligible, ← eq, ← qualifies_iff, marginal]
    cases eligible h.buyer.invoice v <;> simp <;> omega



def qualified (f : File) (v : Cost.Reading) :=
  recoverable f.first v + increments v (allowance f) (tail f)

def AllCosts (f : File) (v : Cost.Reading) :=
  (0 < firstExtra f.first → TransferTariff.Qualifies f.first.old.invoice v) ∧
  (0 < secondExtra f.first → TransferTariff.Qualifies f.first.buyer.invoice v) ∧
  AllEligible v (allowance f) (tail f)

theorem one_price (f v) :
    qualified f v ≤ billed f - baseline f ∧
    (qualified f v = billed f - baseline f ↔ AllCosts f v) := by
  obtain ⟨u,e⟩ := amount_bounds f.first v
  obtain ⟨w,d⟩ := increments_iff v (allowance f) (tail f)
  rw [AllCosts, ← and_assoc, ← e, ← d]
  unfold qualified billed allowance baseline at *
  omega

structure Entry where
  origin : Cost.Origin
  claim : Option Cost.Balance
  deriving Repr, DecidableEq

def book (h : Story) (v : Cost.Reading) (t : Moment) (n : Nat) : Entry :=
  let o := scopeOf h v t
  let xs := byDate h.refunds t
  ⟨o, if o = .usual then some (Cost.pay h.x.m h.x.unit n
    (paidBy h.x.m.old xs) (paidBy h.x.m.next xs)) else none⟩


def Statement (h : Story) (v : Cost.Reading) (t : Moment) (n : Nat) (z : Entry) :=
  TransferTariff.Ground h v z.origin ∧
  match z.claim with
  | none => z.origin ≠ .usual
  | some c => z.origin = .usual ∧ c.move = h.x.m ∧ c.unit = h.x.unit ∧
      c.base = n ∧ c.offset + c.openSum = n ∧ c.offset + c.excess = received h t ∧
      (c.openSum = 0 ∨ c.excess = 0)

theorem book_iff {h t s} (ht : Title h.x t s) (hr : Refunds h t) (v n z) :
    book h v t n = z ↔ Statement h v t n z := by
  cases z with
  | mk o opt =>
    simp only [book, Entry.mk.injEq, Statement, ← ground_iff ht]
    by_cases e : scopeOf h v t = o
    · subst o
      cases opt <;> by_cases a : scopeOf h v t = .usual <;>
        simp [a, Cost.pay_iff, Cost.Calculated, TransferTariff.once ht hr]
    · simp [e]

theorem ordinary_iff {h v t n z} (law : Statement h v t n z) :
    z.claim.isSome = true ↔ Covered h v ∧ h.special = false := by
  obtain ⟨gr,law⟩ := law
  cases k : z.claim with
  | none =>
    rw [k] at law
    have no : ¬ (Covered h v ∧ h.special = false) := by
      intro a
      cases e : z.origin with
      | usual => exact law e
      | outside => rw [e] at gr; exact gr a.1
      | special => rw [e] at gr; exact Bool.noConfusion (gr.2.symm.trans a.2)
    exact iff_of_false (by decide) no
  | some c =>
    rw [k] at law
    rw [law.1] at gr
    exact iff_of_true rfl gr

theorem joint_iff {h v t n z c} (law : Statement h v t n z)
    (has : z.claim = some c) (who p u k) :
    Cost.demand c who p u k = true ↔
    who = h.x.m.debtor ∧ (p = h.x.m.old ∨ p = h.x.m.next) ∧ u = h.x.unit ∧
    0 < k ∧ received h t + k ≤ n := by
  have data := law.2
  rw [has] at data
  obtain ⟨_,m,a,_,o,r,d⟩ := data
  rw [Cost.demand_iff, m, a]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  omega

def bookMore (v : Cost.Reading) (t : Moment) (b : Nat) : List Story → List Entry
  | [] => []
  | h :: hs => book h v t (marginal v b h) :: bookMore v t (b - charge h) hs

def MoreStatements (v : Cost.Reading) (t : Moment) (b : Nat) :
    List Story → List Entry → Prop
  | [], [] => True
  | h :: hs, z :: zs => Statement h v t (marginal v b h) z ∧
      MoreStatements v t (b - charge h) hs zs
  | _, _ => False

theorem bookMore_iff {v t hs} (good : ∀ h ∈ hs, Title h.x t (issued h) ∧ Refunds h t)
    (b zs) : bookMore v t b hs = zs ↔ MoreStatements v t b hs zs := by
  induction hs generalizing b zs with
  | nil => cases zs <;> simp [bookMore, MoreStatements]
  | cons h hs ih =>
    obtain ⟨⟨ht,hr⟩,rest⟩ := List.forall_mem_cons.mp good
    cases zs <;> simp [bookMore, MoreStatements, book_iff ht hr, ih rest]

def ledger (f : File) (v : Cost.Reading) (t : Moment) :=
  Entry.mk (scopeOf f.first v t) (legal f.first v t) ::
    bookMore v t (allowance f) (tail f)

def Statements (f : File) (v : Cost.Reading) (t : Moment) : List Entry → Prop
  | [] => False
  | z :: zs => Statement f.first v t (recoverable f.first v) z ∧
      MoreStatements v t (allowance f) (tail f) zs

theorem ledger_iff {f t} (ok : Valid f t) (v zs) :
    ledger f v t = zs ↔ Statements f v t zs := by
  have good : ∀ h ∈ steps f, Title h.x t (issued h) ∧ Refunds h t := by
    intro h m
    obtain ⟨_,_,_,_,_,_,r⟩ := lines ok h m
    exact ⟨every_title ok.1.1 h m, r⟩
  unfold steps at good
  obtain ⟨⟨ht,hr⟩,rest⟩ := List.forall_mem_cons.mp good
  change book f.first v t (recoverable f.first v) :: bookMore v t (allowance f) (tail f) = zs ↔ _
  cases zs <;> simp [Statements,
    book_iff ht hr, bookMore_iff rest]



def Exact (z : Entry) := ∃ c, z.claim = some c ∧ c.openSum = 0 ∧ c.excess = 0

theorem exact_amount {h t v n z} (law : Statement h v t n z) (paid : Exact z) :
    repaid t h = n := by
  obtain ⟨c,has,a,b⟩ := paid
  have data := law.2
  rw [has] at data
  obtain ⟨_,_,_,_,p,q,_⟩ := data
  unfold repaid
  omega

theorem exact_more {v t b hs zs} (law : MoreStatements v t b hs zs)
    (paid : ∀ z ∈ zs, Exact z) :
    total (repaid t) hs = increments v b hs := by
  induction hs generalizing b zs with
  | nil => rfl
  | cons h hs ih =>
    cases zs with
    | nil => exact False.elim law
    | cons z zs =>
      rw [MoreStatements] at law
      obtain ⟨p,q⟩ := List.forall_mem_cons.mp paid
      rw [total, increments, exact_amount law.1 p, ih law.2 q]

theorem exact_total {f v t zs} (law : Statements f v t zs) (paid : ∀ z ∈ zs, Exact z) :
    receipts f t = qualified f v := by
  cases zs with
  | nil => exact False.elim law
  | cons z zs =>
    rw [Statements] at law
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp paid
    rw [receipts, steps, total, exact_amount law.1 p, exact_more law.2 q, qualified]

end Dogma.Cession.TariffSequence
