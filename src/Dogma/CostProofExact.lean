import Dogma.CostProof
import Dogma.AgencyTripleAudit



set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.CostProof
open Shares (Part Units)
open EventKeys (Unique)

theorem split (xs ys : Units) : Unique (xs ++ ys) ↔
    Unique xs ∧ Unique ys ∧ ∀ n ∈ xs, n ∉ ys := by
  induction xs with
  | nil => simp [Unique.nil]
  | cons a xs ih =>
    constructor
    · intro u
      cases u with
      | add e h =>
        obtain ⟨p,q,m⟩ := ih.mp h
        change a ∉ xs ++ ys at e
        rw [Joint.append,not_or] at e
        refine ⟨.add e.1 p,q,?_⟩
        intro n k
        rcases List.mem_cons.mp k with rfl|v
        · exact e.2
        exact m n v
    rintro ⟨p,q,m⟩
    cases p with
    | add e h =>
      exact .add (fun k => (Joint.append ..).mp k |>.elim e (m a (by simp)))
        (ih.mpr ⟨h,q,fun n v => m n (List.mem_cons_of_mem _ v)⟩)

def Apart : List Part → Prop
  | [] => True
  | d::ds => (∀ n ∈ d.pieces, ∀ y ∈ ds, n ∉ y.pieces) ∧ Apart ds

theorem separate (ds : List Part) (u : ∀ d ∈ ds, Unique d.pieces) :
    Unique (Shares.all ds) ↔ Apart ds := by
  induction ds with
  | nil => exact ⟨fun _ => True.intro,fun _ => .nil⟩
  | cons d ds ih =>
    change Unique (d.pieces ++ Shares.all ds) ↔ _
    rw [split,ih (fun y h => u y (List.mem_cons_of_mem _ h))]
    simp only [Apart,u d (by simp),true_and,Shares.all,Joint.collect,not_exists,not_and]
    exact and_comm

theorem distinctParts (r x b) (h : Certified r x) :
    ∀ d ∈ parts r x b, Unique d.pieces := by
  intro d hd
  rcases (part_iff ..).mp hd with ⟨_,i,hi,c,hc,k,rfl⟩|⟨_,a,m,rfl⟩
  · exact (priced r x h i hi c hc k).2.2.1
  exact (h.2.2.1.1.2.2.2.2 a m).2.2.1

def sumLines {α : Type} (f : α → Nat) (as : List α) :=
  (as.map f).foldr Nat.add 0



def gross (r : Reading) (x : File) (b : Bool) :=
  (if r.basis = .specific ∨ b = true then
    sumLines (fun a => Billing.net r.view a.cost x.assessed) (x.expenses r.view) else 0) +
  (if b then sumLines (fun a => a.loss.units) (x.others r.labor) else 0)

theorem lengths {α : Type} (xs : List α) (f : α → Part) (g : α → Nat)
    (e : ∀ a ∈ xs, (f a).pieces.length = g a) :
    (Shares.all (xs.map f)).length = sumLines g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change ((f a).pieces ++ Shares.all (xs.map f)).length = g a + sumLines g xs
    rw [List.length_append,e a (by simp),ih (fun i m => e i (List.mem_cons_of_mem _ m))]

theorem size (xs ys : List Part) :
    (Shares.all (xs ++ ys)).length = (Shares.all xs).length + (Shares.all ys).length := by
  induction xs with
  | nil => simp [Shares.all,List.bind]
  | cons d xs ih =>
    change (d.pieces ++ Shares.all (xs ++ ys)).length =
      (d.pieces ++ Shares.all xs).length + (Shares.all ys).length
    rw [List.length_append,List.length_append,ih,Nat.add_assoc]

theorem beforeOverlap (r x b) (h : Certified r x) :
    (Shares.all (parts r x b)).length = gross r x b := by
  have a := lengths (x.expenses r.view) material
    (fun i => Billing.net r.view i.cost x.assessed) (by
      intro i m
      have p := ((each_iff ..).mpr h.2.2.2 i m).1.2.2.2.1 i rfl
      exact ((Billing.cost ..).mp p.1).2.symm)
  have c := lengths (x.others r.labor) harm (fun i => i.loss.units)
    (fun i m => (h.2.2.1.1.2.2.2.2 i m).2.2.2)
  rw [parts,size,gross]
  cases b <;> cases q : r.basis <;> simp only [q,if_true,if_false,Bool.false_eq_true,a,c]
    <;> simp [a,c] <;> rfl

theorem recoverable (r x b) (h : Journal r x b) :
    ∀ n ∈ Pay.assigned x.paid, n ∈ Shares.covered (parts r x b) := by
  intro n m
  obtain ⟨p,q,j⟩ := (Joint.collect ..).mp m
  obtain ⟨_,_,_,_,d,k,_,u⟩ := h.2 p q
  exact (units_iff ..).mpr ⟨d,k,u n j⟩

theorem cash (ps : Pay.Log) (h : ∀ p ∈ ps, p.paid.what.units = p.pieces.length) :
    Pay.transferred ps = (Pay.assigned ps).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change p.paid.what.units + Pay.transferred ps = (p.pieces ++ Pay.assigned ps).length
    rw [h p (by simp),ih (fun i m => h i (List.mem_cons_of_mem _ m)),List.length_append]



def Account (r : Reading) (x : File) (b : Bool) (z : Pay.Result) :=
  z.due = (Shares.covered (parts r x b)).length ∧ z.sent = Pay.transferred x.paid ∧
  z.applied = (Shares.once (Pay.assigned x.paid)).length ∧
  z.balance + z.applied = z.due ∧ z.applied + z.repeated = z.sent

theorem account_iff (r x b z) (h : Journal r x b) :
    Pay.statement (parts r x b) x.paid = z ↔ Account r x b z := by
  have s := Shares.net _ _ (Shares.distinct _) (recoverable _ _ _ h)
  have cap := Shares.capped (Pay.assigned x.paid)
  have count := cash x.paid (fun p m => (h.2 p m).2.2.1)
  constructor
  · rintro rfl
    refine ⟨rfl,rfl,rfl,s,?_⟩
    simp only [Pay.statement,count]
    omega
  cases z with
  | mk d t p n k =>
    simp only [Account,Pay.statement,Shares.total,Pay.Result.mk.injEq]
    omega

theorem exact_iff (r x b z) : (b,z) ∈ answers r x ↔
    Certified r x ∧ x.liable.allows b = true ∧ Journal r x b ∧ Account r x b z := by
  rw [answers_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun j => account_iff r x b z j

theorem addition (r x b z) (h : (b,z) ∈ answers r x) :
    z.due ≤ gross r x b ∧ (z.due = gross r x b ↔ Apart (parts r x b)) ∧
    (z.due < gross r x b ↔ ¬ Apart (parts r x b)) := by
  obtain ⟨k,_,_,a⟩ := (exact_iff ..).mp h
  have q := Shares.capped (Shares.all (parts r x b))
  rw [← beforeOverlap r x b k,a.1,Shares.covered, Shares.amount,
    separate _ (distinctParts _ _ _ k)]
  refine ⟨q,Iff.rfl,?_⟩
  rw [← separate _ (distinctParts r x b k),← Shares.amount]
  omega

theorem allocation (r x b z) (h : (b,z) ∈ answers r x) :
    z.balance + z.applied = z.due ∧ z.applied + z.repeated = z.sent ∧
    (z.applied = z.sent ↔ Unique (Pay.assigned x.paid)) ∧
    (z.repeated = 0 ↔ Unique (Pay.assigned x.paid)) ∧
    (z.balance + z.sent = z.due ↔ Unique (Pay.assigned x.paid)) := by
  obtain ⟨_,_,j,_,s,p,u,v⟩ := (exact_iff ..).mp h
  have count := cash x.paid (fun a m => (j.2 a m).2.2.1)
  simp only [← Shares.amount,← count,← s,← p]
  refine ⟨u,v,?_,?_,?_⟩ <;> constructor <;> intro m <;> omega

theorem two (r x b z) (h : (b,z) ∈ answers r x) (p q) (e : x.paid = [p,q]) :
    z.repeated = 0 ↔ ∀ n ∈ p.pieces, n ∉ q.pieces := by
  have j := ((exact_iff ..).mp h).2.2.1.2
  rw [e] at j
  have a := (j p (by simp)).2.2.2.1
  have c := (j q (by simp)).2.2.2.1
  rw [(allocation r x b z h).2.2.2.1,e]
  change Unique (p.pieces ++ (q.pieces ++ [])) ↔ _
  simp only [List.append_nil,split,a,c,true_and]

theorem unpaidUnit (r x b n) :
    n ∈ Shares.left (Shares.covered (parts r x b)) (Pay.assigned x.paid) ↔
    (∃ d, Entitled r x b d ∧ n ∈ d.pieces) ∧ ∀ p ∈ x.paid, n ∉ p.pieces := by
  simp only [Shares.remains,units_iff,Pay.assigned,Joint.collect,not_exists,not_and]

theorem discharged (r x b z) (h : (b,z) ∈ answers r x) :
    z.balance = 0 ↔ ∀ d, Entitled r x b d → ∀ n ∈ d.pieces,
      ∃ p ∈ x.paid, n ∈ p.pieces := by
  obtain ⟨_,_,_,rfl⟩ := (answers_iff ..).mp h
  change (Shares.left (Shares.covered (parts r x b)) (Pay.assigned x.paid)).length = 0 ↔ _
  rw [List.length_eq_zero]
  constructor
  · intro empty d k n m
    apply Classical.byContradiction
    intro a
    have u := (unpaidUnit r x b n).mpr ⟨⟨d,k,m⟩,fun p v o => a ⟨p,v,o⟩⟩
    rw [empty] at u
    cases u
  intro cover
  cases e : Shares.left (Shares.covered (parts r x b)) (Pay.assigned x.paid) with
  | nil => rfl
  | cons n ns =>
    obtain ⟨⟨d,k,m⟩,a⟩ := (unpaidUnit r x b n).mp (by rw [e];simp)
    obtain ⟨p,v,o⟩ := cover d k n m
    exact False.elim (a p v o)


theorem subtraction (r x b z) (h : (b,z) ∈ answers r x) :
    z.balance = z.due - z.sent ↔ Unique (Pay.assigned x.paid) ∨ z.balance = 0 := by
  obtain ⟨a,c,_,d,_⟩ := allocation r x b z h
  rw [← d]
  omega



theorem cancellation (r x b z) (h : (b,z) ∈ answers r x) :
    z.balance = gross r x b - z.sent ↔
      gross r x b - z.due = z.repeated ∨
      (z.balance = 0 ∧ gross r x b ≤ z.sent) := by
  have ub := (addition r x b z h).1
  obtain ⟨a,c,_⟩ := allocation r x b z h
  generalize gross r x b = n at ub ⊢
  rw [Nat.sub_eq_iff_eq_add ub]
  by_cases k : z.sent ≤ n
  · rw [eq_comm, Nat.sub_eq_iff_eq_add k]
    constructor
    · intro hn;left;omega
    rintro (hn|⟨m,l⟩)
    · omega
    rw [m,Nat.zero_add]
    exact Nat.le_antisymm l k
  have m : n ≤ z.sent := by omega
  rw [Nat.sub_eq_zero_of_le m]
  omega

theorem union (xs ys : Units) (hx : Unique xs) :
    Shares.once (xs ++ ys) = Shares.left xs ys ++ Shares.once ys := by
  induction hx with
  | nil => rfl
  | @add a xs k _ ih =>
    rw [List.cons_append,Shares.once]
    by_cases q : a ∈ ys <;> simp [Joint.append,k,q,ih,Shares.left]

theorem twoAmounts (r x b z) (h : (b,z) ∈ answers r x) (p q) (e : x.paid = [p,q]) :
    z.applied = (Shares.left p.pieces q.pieces).length + q.pieces.length ∧
    z.repeated + (Shares.left p.pieces q.pieces).length = p.pieces.length := by
  obtain ⟨_,_,j,_,s,d,_,v⟩ := (exact_iff ..).mp h
  rw [s,cash x.paid (fun p m => (j.2 p m).2.2.1)] at v
  have m := j.2
  rw [e] at m d v
  have a := (m p (by simp)).2.2.2.1
  have c := (m q (by simp)).2.2.2.1
  have eq : Pay.assigned [p,q] = p.pieces ++ q.pieces := by
    change p.pieces ++ (q.pieces ++ []) = _
    rw [List.append_nil]
  rw [eq,union _ _ a,Shares.fixed _ c,List.length_append] at d
  rw [eq,List.length_append] at v
  exact ⟨d,by omega⟩



theorem increment (a : Part) (ds : List Part) (h : Unique a.pieces) :
    Shares.total (a::ds) =
      (Shares.left a.pieces (Shares.covered ds)).length + Shares.total ds ∧
    (Shares.total (a::ds) = Shares.total ds ↔
      ∀ n ∈ a.pieces, ∃ d ∈ ds, n ∈ d.pieces) := by
  have eq : Shares.total (a::ds) =
      (Shares.left a.pieces (Shares.covered ds)).length + Shares.total ds := by
    change (Shares.once (a.pieces ++ Shares.all ds)).length = _
    rw [union _ _ h,List.length_append]
    simp only [Shares.total,Shares.covered,Shares.left,Shares.member]
  refine ⟨eq,?_⟩
  have cancel (m n : Nat) : m + n = n ↔ m = 0 := by omega
  rw [eq,cancel,List.length_eq_zero]
  constructor
  · intro e n m
    apply (Shares.eligible ..).mp
    apply Classical.byContradiction
    intro k
    have p := (Shares.remains ..).mpr ⟨m,k⟩
    rw [e] at p
    cases p
  intro covered
  cases e : Shares.left a.pieces (Shares.covered ds) with
  | nil => rfl
  | cons n ns =>
    have m := (Shares.remains a.pieces (Shares.covered ds) n).mp (by rw [e];simp)
    exact False.elim (m.2 ((Shares.eligible ..).mpr (covered n m.1)))

private theorem perKey {α : Type} (f : α → Key) (xs : List α) (u : Unique (xs.map f))
    (a b : α) (ha : a ∈ xs) (hb : b ∈ xs) (eq : f a = f b) : a = b := by
  induction xs with
  | nil => cases ha
  | cons y ys ih =>
    cases u with
    | add p h =>
      rcases List.mem_cons.mp ha with rfl|s <;> rcases List.mem_cons.mp hb with t|t
      · exact t.symm
      · exact False.elim (p (List.mem_map.mpr ⟨b,t,eq.symm⟩))
      · subst b
        exact False.elim (p (List.mem_map.mpr ⟨a,s,eq⟩))
      exact ih h s t


theorem matching (x : File) (h : x.Joined) :
    (∀ i ∈ x.bills, ∃ c ∈ x.charges, c.invoiceKey = i.what.key ∧
      ∀ d ∈ x.charges, d.invoiceKey = i.what.key → d = c) ∧
    (∀ c ∈ x.charges, ∃ i ∈ x.bills, c.invoiceKey = i.what.key ∧
      ∀ j ∈ x.bills, c.invoiceKey = j.what.key → j = i) := by
  obtain ⟨names,_,uc,f,g,_⟩ := h
  have ui : Unique (x.bills.map (·.what.key)) := by
    cases names with
    | add _ h =>
      cases h with
      | add _ h =>
        exact (split ..).mp ((split ..).mp ((split ..).mp h).1).1 |>.1
  constructor
  · intro i m
    obtain ⟨c,n,k⟩ := f i m
    exact ⟨c,n,k,fun d l q => perKey _ _ uc d c l n (q.trans k.symm)⟩
  intro c m
  obtain ⟨i,n,k⟩ := g c m
  exact ⟨i,n,k,fun j l q => perKey _ _ ui j i l n (q.symm.trans k)⟩

open Postings (scenario)
open Postings.Triple (Books review claim prepare Accepted)
open Agency.Ledger (known)



theorem triple_iff (r : Reading) (x : File) (a : Rights.Expense)
    (v : Recipient.Reading) (y : Rights.Case) (m : Books) (b z)
    (route : x.order.j.way = .self) (join : x.Joined)
    (one : x.expenses r.view = [a]) (same : claim v y m x.seen = x.slice r (some a))
    (refunds : m.details = x.refunds) :
    (b,z) ∈ review r.basis v y m x.seen ↔
    Accepted v y m x.seen ∧
    Postings.Stable v m.work.receiver (known m.work.paths x.seen)
      (prepare v y m x.seen) m.details x.seen ∧ (b,z) ∈ answers r x := by
  rw [single_iff r x a b z one,← same,← refunds,← Postings.Triple.verified,← Postings.second_iff]
  simp only [route,join,true_and,review,Postings.settle,claim]
  split
  · split <;> simp_all only [true_and,false_and,List.not_mem_nil]
  simp_all only [false_and,List.not_mem_nil]

end Dogma.Redress.Replacement.Repair.CostProof
