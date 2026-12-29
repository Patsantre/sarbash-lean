import Dogma.ReturnAndLoss

set_option autoImplicit false
namespace Dogma.Cession.Exchange.ReturnAndLoss
open Bank Bank.Receipts


def combined (i : Inventory) := expenses i.b i.f i.ns ++ i.docs.map (paper i)

def audit (i : Inventory) (v : Return.Test) :=
  (auditCosts i.b.x i.b.u v i.b.t i.b.seen i.b.ps (combined i)).map Report.title

theorem items {i : Inventory} (f : Facts i.b i.f i.ns) :
    (combined i).map Expense.item = inventoryRows i := by
  obtain ⟨q,h⟩ := f.1
  simp only [combined,expenses_eq h,List.map_append,List.map_map,Function.comp_def,
    inventoryRows,rows]

theorem price_record {b : Book} (h : valid b.x b.t b.ps = true)
    {p} (j : p ∈ b.ps) : p.deal = b.x.contract := by
  cases t : term b.x with
  | none =>
    simp only [valid,t,Bool.and_eq_true] at h
    cases e : b.ps <;> simp [e,List.isEmpty] at h j
  | some z =>
    simp only [valid,t,Bool.and_eq_true,entries_iff] at h
    exact (h.2.2.2.2.1 p j).2.2.2.1.trans (reversed _ _ t).2.2.1

theorem tagged {i : Inventory} (f : Facts i.b i.f i.ns) (d : Documents i)
    {w} (j : w ∈ i.docs) : attached i.b.x i.b.ps (paper i w) = true := by
  obtain ⟨q,h⟩ := f.1
  have live := (exact_service d w.payment).mp ⟨w,j,rfl⟩
  obtain ⟨n,mem⟩ : ∃ n, n ∈ i.ns := by
    have ne := h.2.2.1
    cases k : i.ns with
    | nil => contradiction
    | cons a _ => exact ⟨a,by simp⟩
  have free := (((Bank.same ..).mp (f.2.1.2.2.2 n mem).2.1).2
    w.payment live.1 live.2.2.1).1
  have fresh (p) (k : p ∈ i.b.ps) : p.uid ≠ w.payment.uid := by
    intro eq
    have same := Trace.unique_id d.2.2.2.2.2.2.2.2.1 (h.2.2.2.2.2.2.1 p k) live.1 eq
    exact d.2.1 (live.2.1.symm.trans (same ▸ price_record f.2.2.1 k))
  obtain ⟨move,deal,_⟩ := d.2.2.2.2.2.2.1 w j
  simp [attached,paper,d.1,move,deal,free,List.all_eq_true]
  exact fresh

theorem bundled {i : Inventory} (f : Facts i.b i.f i.ns) (d : Documents i) :
    bundle i.b.x i.b.ps (combined i) = true := by
  obtain ⟨q,a⟩ := f.1
  have uniq := d.2.2.2.2.2.2.2.1
  rw [← items f,List.map_map] at uniq
  simp only [bundle,Bool.and_eq_true,Many.distinct_iff,List.all_eq_true]
  refine ⟨⟨(ready a f.2.1).1,uniq⟩,?_⟩
  intro c j
  rw [combined,expenses_eq a] at j
  rcases Joint.append.mp j with k|k
  · obtain ⟨n,m,rfl⟩ := List.mem_map.mp k
    exact (row_facts (f.2.1.2.2.2 n m)).2.1
  · obtain ⟨w,m,rfl⟩ := List.mem_map.mp k
    exact tagged f d m

theorem qualified_service {i : Inventory} (f : Facts i.b i.f i.ns) (d : Documents i)
    {w} (j : w ∈ i.docs) :
    let x := (paper i w).item
    Return.eligible i.b.x.m [.foundational i.b.u.ground] i.b.t.day i.b.seen.day x = true ∧
    x.cause ∈ Return.basis i.b.x.m (risk i.b) x.incurred i.b.seen.day [found i.b.x i.b.u] ∧
    i.b.x.m.date.day ≤ x.incurred ∧ x.incurred ≤ x.known ∧ x.included ≤ x.expense-x.anyway := by
  obtain ⟨move,_,cause,_,_,start,know,_,seen,cap⟩ := d.2.2.2.2.2.2.1 w j
  have cut := ((exact_service d _).mp ⟨w,j,rfl⟩).2.2.1
  simp only [Moment.through_iff] at start know seen cut
  have hs : i.b.x.m.date.day ≤ w.payment.time.day := by omega
  have ht : w.payment.time.day ≤ i.b.t.day := by omega
  have hk : w.available.day ≤ i.b.seen.day := by omega
  simp only [paper,grounds f.2.1.2.2.1 _ hs]
  exact ⟨by simp [Return.eligible,move,cause,ht,hk],by simp [cause],hs,by omega,
    Nat.le_sub_of_add_le cap⟩

theorem retained {i v} (h : Admissible i v) :
    let xs := inventoryRows i
    xs.filter (Return.eligible i.b.x.m [.foundational i.b.u.ground] i.b.t.day i.b.seen.day) = xs ∧
    (∀ x ∈ xs, x.cause ∈ Return.basis i.b.x.m (risk i.b) x.incurred i.b.seen.day
      [found i.b.x i.b.u]) ∧
    (∀ x ∈ xs, i.b.x.m.date.day ≤ x.incurred ∧ x.incurred ≤ x.known ∧
      x.included ≤ x.expense-x.anyway) := by
  obtain ⟨f,_,d,cap,_⟩ := h
  obtain ⟨keep,why,amounts⟩ := all_rows f.2.1.2.2
  let test := Return.eligible i.b.x.m [.foundational i.b.u.ground] i.b.t.day i.b.seen.day
  have ok (x) (j : x ∈ inventoryRows i) : test x = true ∧
      x.cause ∈ Return.basis i.b.x.m (risk i.b) x.incurred i.b.seen.day [found i.b.x i.b.u] ∧
      i.b.x.m.date.day ≤ x.incurred ∧ x.incurred ≤ x.known ∧ x.included ≤ x.expense-x.anyway := by
    rcases Joint.append.mp j with k|k
    · have l : x ∈ (rows i.b i.ns).filter test := by dsimp [test]; rwa [keep]
      exact ⟨(List.mem_filter.mp l).2,why x k,amounts.mpr cap x k⟩
    · obtain ⟨w,m,rfl⟩ := List.mem_map.mp k
      exact qualified_service f d m
  refine ⟨?_,fun x j => (ok x j).2.1,fun x j => (ok x j).2.2⟩
  generalize inventoryRows i = xs at ok ⊢
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    specialize ih (fun y j => ok y (List.mem_cons.mpr (.inr j)))
    have yes := (ok x (by simp)).1
    dsimp [test] at yes
    simp only [List.filter,yes,ih]

theorem components {i v a} (h : Founded i v a) :
    Return.sum Return.Cost.included (inventoryRows i) = overlap i ∧
    Return.sum (fun x => x.expense - x.anyway) (inventoryRows i) =
      a.damage + overlap i := by
  obtain ⟨⟨f,_,d,_⟩,_,_,_,_,n,o⟩ := h
  obtain ⟨q,j⟩ := f.1
  obtain ⟨included,s⟩ := totals f.2.1.2.2
  rw [outlay_eq j] at s
  have other := further_balance d
  have extra : Return.sum Return.Cost.included (i.docs.map fun w => (paper i w).item) =
      Return.sum Voucher.included i.docs ∧
      Return.sum (fun x => x.expense-x.anyway) (i.docs.map fun w => (paper i w).item) =
        further i + Return.sum Voucher.included i.docs := by
    have ok := d.2.2.2.2.2.2.1
    unfold further
    generalize i.docs = ws at ok ⊢
    induction ws with
    | nil => exact ⟨rfl,rfl⟩
    | cons w ws ih =>
      have bound := (ok w (by simp)).2.2.2.2.2.2.2.2.2
      specialize ih (fun x k => ok x (List.mem_cons.mpr (.inr k)))
      simp only [List.map_cons,paper,Return.sum,Return.net] at ih ⊢
      constructor <;> omega
  have append (g : Return.Cost → Nat) (xs ys) :
      Return.sum g (xs ++ ys) = Return.sum g xs + Return.sum g ys := by
    induction xs with
    | nil => simp [Return.sum]
    | cons x xs ih =>
      change g x + Return.sum g (xs ++ ys) = g x + Return.sum g xs + Return.sum g ys
      rw [ih,Nat.add_assoc]
  simp only [inventoryRows,append,extra.1,extra.2,included,overlap,Basis.damage]
  exact ⟨True.intro,by omega⟩



theorem audit_due {i v a} (h : Founded i v a) :
    audit i v = some (.invalid (.due a.refund a.damage)) := by
  obtain ⟨f,mode,d,_,le⟩ := h.1
  obtain ⟨q,j⟩ := f.1
  obtain ⟨_,sale,_⟩ := ready j f.2.1
  obtain ⟨ok,t⟩ := f.2.2
  have reason := f.2.1.2.2.1
  obtain ⟨date,_,positive,_⟩ := (formed_iff ..).mp ((Bool.and_eq_true ..).mp ok).1
  have start : i.b.x.m.date.day ≤ i.b.t.day := by
    simp only [Moment.through_iff] at date; omega
  have stop : i.b.t.day ≤ i.b.seen.day := by
    simp only [Moment.through_iff] at t; omega
  have r := h.2.2.2.2.1
  obtain ⟨keep,cause,validity⟩ := retained h.1
  obtain ⟨inc,total⟩ := components h
  have ids := d.2.2.2.2.2.2.2.1
  have rep := (report_iff i.b.x i.b.u v i.b.t i.b.seen i.b.ps (inventoryRows i) _).mpr
    ⟨ok,t,rfl⟩
  rw [audit,auditCosts,if_pos (bundled f d),items f,rep]
  refine congrArg some ((invalid_iff _ _ _ _ _ _ _ _ _ rep).mpr ⟨reason,sale,?_⟩)
  change Return.claim i.b.x.m (risk i.b) v .entire (paid i.b.x i.b.t i.b.ps)
    i.b.x.right.b.units i.b.x.right.b.units i.b.t.day i.b.seen.day
    [found i.b.x i.b.u] (inventoryRows i) = _
  refine (Return.due_iff ..).mpr ?_
  simp only [grounds reason _ start,keep,inc,total]
  rw [← r] at le
  exact ⟨rfl,rfl,ids,.head _,start,stop,by rw [mode]; rfl,cause,
    ⟨positive,Nat.le_refl _,r⟩,ids,validity,le,True.intro⟩

theorem audit_iff {i v} (ok : Admissible i v) (r d) :
    audit i v = some (.invalid (.due r d)) ↔
    ∃ a, basis i v = some a ∧ a.refund = r ∧ a.finance + a.other = d := by
  obtain ⟨a,h⟩ := (existence ..).mpr ok
  rw [audit_due ((basis_iff ..).mp h)]
  simp [h,Basis.damage]


theorem wrong_bank {i : Inventory} {e} (j : e ∈ receipts i.b i.f)
    (bad : e.what.recipient ≠ i.f.bank) (v) : basis i v = none := by
  rw [refused_iff]
  intro ok
  have yes := (available_iff i.b i.f i.ns v).mpr ok.1
  rw [diverted j bad] at yes
  contradiction

theorem service_missing {i : Inventory} {e} (j : e ∈ serviceRows i)
    (lost : ∀ w ∈ i.docs, w.payment ≠ e) (v) : basis i v = none := by
  rw [refused_iff]
  intro ok
  obtain ⟨w,k,eq⟩ := (exact_service ok.2.2.1 _).mpr ((service_iff ..).mp j)
  exact lost w k eq



theorem ordered_eq {xs ys : Entries} (a : Trace.Admissible xs) (b : Trace.Admissible ys)
    (same : ∀ e, e ∈ xs ↔ e ∈ ys) : xs = ys := by
  induction a generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ => have := (same y).mpr (by simp); contradiction
  | cons x xs _ sep ih =>
    cases b with
    | nil => have := (same x).mp (by simp); contradiction
    | cons y ys tail apart =>
      have eq : x = y := by
        by_cases h : x = y
        · exact h
        have j := (List.mem_cons.mp ((same x).mp (by simp))).resolve_left h
        have k := (List.mem_cons.mp ((same y).mpr (by simp))).resolve_left (Ne.symm h)
        have u := (sep y k).2
        have v := (apart x j).2
        omega
      subst y
      refine congrArg (List.cons x) (ih tail ?_)
      intro e
      by_cases he : e = x
      · subst e
        exact ⟨fun h => ((sep x h).1 rfl).elim,fun h => ((apart x h).1 rfl).elim⟩
      simpa [he] using same e

theorem volume_rows (z : Bond) (t : Moment) (es : Entries) :
    volume z t es = Return.sum (fun e => e.what.units)
      (es.filter fun e => e.time.through t && z.direct e) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [volume,ih]
    cases a : e.time.through t <;> cases b : z.direct e <;>
      simp [List.filter,a,b,Return.sum]



theorem price_source {i v} (ok : Admissible i v) :
    ∃ z, term i.b.x = some z ∧
      Received z.bond i.b.t i.b.s.entries (paid i.b.x i.b.t i.b.ps) := by
  obtain ⟨f,_,d,_⟩ := ok
  obtain ⟨q,h⟩ := f.1
  have ordered := d.2.2.2.2.2.2.2.2.1
  have sale := d.1
  have existsTerm : ∃ z, term i.b.x = some z := by
    cases t : i.b.x.offer <;> simp [denomination,term,t] at sale ⊢
  obtain ⟨z,termEq⟩ := existsTerm
  have validPrice := f.2.2.1
  simp only [valid,termEq,Bool.and_eq_true,entries_iff] at validPrice
  obtain ⟨_,_,_,ps,rowsOK,_⟩ := validPrice
  let test := fun e : Item Delivery => e.time.through i.b.t && z.bond.direct e
  have every (e) (j : e ∈ i.b.ps) : test e = true := by
    obtain ⟨_,_,t,yes⟩ := rowsOK e j
    exact (Bool.and_eq_true ..).mpr ⟨t,(direct_iff ..).mpr yes⟩
  have full : i.b.s.entries.filter test = i.b.ps := by
    apply ordered_eq (Trace.ordered_subset ordered _) ps
    intro e
    rw [List.mem_filter]
    constructor
    · rintro ⟨j,k⟩
      obtain ⟨t,c⟩ := (Bool.and_eq_true ..).mp k
      obtain ⟨deal,purpose,_,n⟩ := (direct_iff ..).mp c
      obtain ⟨_,_,a,b,_⟩ := reversed _ _ termEq
      exact ((Bank.present ..).mp f.2.1.2.1) e j (deal.trans a) (purpose.trans b) t n
    · exact fun j => ⟨h.2.2.2.2.2.2.1 e j,every e j⟩
  have kept : i.b.ps.filter test = i.b.ps := by
    apply ordered_eq (Trace.ordered_subset ps _) ps
    intro e
    rw [List.mem_filter]
    exact ⟨And.left,fun j => ⟨j,every e j⟩⟩
  refine ⟨z,termEq,(received_iff ..).mp ?_⟩
  simp only [paid,bill,termEq,Option.map,Option.getD,statement,volume_rows]
  exact congrArg (Return.sum (fun e : Item Delivery => e.what.units)) (full.trans kept.symm)


theorem service_source {i : Inventory} (d : Documents i) :
    Received (serviceBond i) i.b.t i.b.s.entries (servicePaid i) := by
  have ordered := d.2.2.2.2.2.2.2.2.1
  have same : (i.b.s.entries.filter fun e => e.time.through i.b.t && (serviceBond i).direct e)
      = serviceRows i := by
    apply ordered_eq (Trace.ordered_subset ordered _)
      (Trace.ordered_subset (Trace.ordered_subset ordered _) _)
    intro e
    change _ ↔ e ∈ serviceRows i
    rw [List.mem_filter,Bool.and_eq_true,direct_iff,service_iff]
    constructor
    · rintro ⟨j,t,k⟩
      exact ⟨j,k.1,t,k.2.1⟩
    · intro h
      obtain ⟨w,j,rfl⟩ := (exact_service d _).mpr h
      exact ⟨h.1,h.2.2.1,(d.2.2.2.2.2.2.1 w j).2.2.2.2.1⟩
  rw [← received_iff,volume_rows,same]
  rfl

theorem sources {i v a} (h : Founded i v a) :
    ∃ z q, term i.b.x = some z ∧ Additional i.b i.f i.ns q ∧
      Received z.bond i.b.t i.b.s.entries a.refund ∧
      Received q.charge i.b.t i.b.s.entries
        (a.finance + Return.sum Need.included i.ns + Return.sum Need.anyway i.ns) ∧
      Received (serviceBond i) i.b.t i.b.s.entries
        (a.other + Return.sum Voucher.included i.docs + Return.sum Voucher.anyway i.docs) := by
  obtain ⟨z,j,p⟩ := price_source h.1
  obtain ⟨q,k⟩ := h.1.1.1
  obtain ⟨ok,_,_,_,r,n,o⟩ := h
  rw [r,n,o]
  exact ⟨z,q,j,k,p,(balances k).1,service_source ok.2.2.1⟩

end Dogma.Cession.Exchange.ReturnAndLoss
