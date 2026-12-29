import Dogma.InterestReceipts



set_option autoImplicit false
namespace Dogma.Cession.Exchange.Bank.Receipts
open Interest.Bonds (issue issue_iff)

def checkRow (b : Book) (n : Need) :=
  (money b.x n.account b.t b.seen b.ps).isSome &&
  reconcile b.x b.s n.account b.t b.ps && shows b.u n.account n b.seen

def Checked (b : Book) (n : Need) :=
  (∃ p, money b.x n.account b.t b.seen b.ps = some p) ∧
  reconcile b.x b.s n.account b.t b.ps = true ∧
  b.u.ground = n.defect ∧ n.forced = .yes ∧ b.u.known.through n.available = true ∧
  n.account.known.through n.available = true ∧ n.available.through b.seen = true ∧
  n.anyway ≤ (event n).what.units

theorem checkRow_iff (b n) : checkRow b n = true ↔ Checked b n := by
  cases k : money b.x n.account b.t b.seen b.ps <;>
    simp [checkRow,Checked,k,shows,event,and_assoc]

def check (b : Book) (ns : List Need) :=
  empty b.x b.s b.t b.seen && prices b.x b.s b.t b.ps &&
  answer b.x b.u b.seen == .yes && ns.all (checkRow b)

def Prior (b : Book) (ns : List Need) :=
  empty b.x b.s b.t b.seen = true ∧ prices b.x b.s b.t b.ps = true ∧
  answer b.x b.u b.seen = .yes ∧ ∀ n ∈ ns, Checked b n

theorem check_iff (b ns) : check b ns = true ↔ Prior b ns := by
  simp [check,Prior,List.all_eq_true,checkRow_iff,and_assoc]

def line (b : Book) (n : Need) : Expense := cost b.x b.u n.account n



def expenses (b : Book) (f : Finance) (ns : List Need) : List Expense :=
  List.zipWith (fun e n => cost b.x b.u {n.account with receipt := e} n) (receipts b f) ns

theorem expenses_eq {b f ns q} (a : Additional b f ns q) :
    expenses b f ns = ns.map (line b) := by
  unfold expenses
  rw [← a.2.2.2.1]
  clear a
  induction ns with
  | nil => rfl
  | cons n ns ih => exact congrArg (List.cons (line b n)) ih

def assess (b : Book) (f : Finance) (ns : List Need) (v : Return.Test) : Option Report := do
  let q ← issue (period b f) noCurve
  if supplement b f ns q && check b ns then
    auditCosts b.x b.u v b.t b.seen b.ps (expenses b f ns)
  else none

theorem assess_iff (b f ns v r) : assess b f ns v = some r ↔
    (∃ q, Additional b f ns q) ∧ Prior b ns ∧
    auditCosts b.x b.u v b.t b.seen b.ps (ns.map (line b)) = some r := by
  simp only [assess,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨q,h,w⟩
    split at w
    · rename_i k
      obtain ⟨supp,pr⟩ := Bool.and_eq_true _ _ |>.mp k
      have a : Additional b f ns q := ⟨(issue_iff ..).mp h,(supplement_iff ..).mp supp⟩
      rw [expenses_eq a] at w
      exact ⟨⟨q,a⟩,(check_iff ..).mp pr,w⟩
    · contradiction
  · rintro ⟨⟨q,a⟩,pr,w⟩
    exact ⟨q,(issue_iff ..).mpr a.1, by
      rw [if_pos (Bool.and_eq_true _ _ |>.mpr
        ⟨(supplement_iff ..).mpr a.2,(check_iff ..).mpr pr⟩),expenses_eq a,w]⟩



theorem single_iff (b f n v z) :
    (assess b f [n] v).map Report.title = some z ↔
    (∃ q, Additional b f [n] q) ∧
    costs b.x b.u n.account n b.t b.seen b.ps v b.s = some z := by
  rw [recorded,result]
  constructor
  · intro h
    obtain ⟨r,k,w⟩ := Option.map_eq_some.mp h
    obtain ⟨a,⟨e,p,g,all⟩,au⟩ := (assess_iff ..).mp k
    obtain ⟨m,s,d,y,u,c,i,j⟩ := all n (by simp)
    exact ⟨a,e,s,p,m,rfl,d,y,u,c,i,j,g,r,au,w⟩
  · rintro ⟨a,e,s,p,m,_,d,y,u,c,i,j,g,r,au,w⟩
    have pr : Prior b [n] := by
      refine ⟨e,p,g,?_⟩
      simp
      exact ⟨m,s,d,y,u,c,i,j⟩
    rw [(assess_iff b f [n] v r).mpr ⟨a,pr,au⟩]
    exact congrArg some w

theorem single {b f n} (a : ∃ q, Additional b f [n] q) (v : Return.Test) :
    (assess b f [n] v).map Report.title =
    costs b.x b.u n.account n b.t b.seen b.ps v b.s := by
  have eq (z) := (single_iff b f n v z).trans (and_iff_right a)
  cases h : costs b.x b.u n.account n b.t b.seen b.ps v b.s with
  | some z => exact (eq z).mpr h
  | none =>
    cases k : (assess b f [n] v).map Report.title with
    | none => rfl
    | some z => exact False.elim (by have := (eq z).mp k; rw [h] at this; contradiction)



def priceSafe (b : Book) :=
  prices b.x b.s b.t b.ps && b.ps.all (fun e => decide (e ∈ b.s.entries)) &&
  b.s.entries.all (fun e => b.ps.all (fun p => e.uid != p.uid || e == p))

def base (b : Book) (v : Return.Test) :=
  if priceSafe b then auditCosts b.x b.u v b.t b.seen b.ps [] else none

theorem price_safe {b f ns q} (a : Additional b f ns q) (pr : Prior b ns) :
    priceSafe b = true := by
  obtain ⟨_,_,_,_,_,inside,ids⟩ := a.2
  simp only [priceSafe,Bool.and_eq_true,pr.2.1,List.all_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,bne_iff_ne,beq_iff_eq,true_and]
  refine ⟨inside,?_⟩
  intro e i p j
  by_cases k : e.uid = p.uid
  · exact .inr (unique ids i (inside p j) k)
  · exact .inl k


structure Claim where
  claimant : Person
  against : Person
  title : Title
  deriving DecidableEq, Repr

def addressed (b : Book) (r : Report) : Claim := ⟨b.x.m.next,b.x.m.old,r.title⟩

def demand (b : Book) (f : Finance) (ns : List Need) (v : Return.Test) :=
  (assess b f ns v).map (addressed b)




structure Relief where
  claimant : Person
  against : Person
  refund : Nat
  loss : Option Nat
  deriving DecidableEq, Repr

def figures : Option Title → Option (Nat × Nat)
  | some (.invalid (.due r d)) => some (r,d)
  | _ => none

def relief (b : Book) (f : Finance) (ns : List Need) (v : Return.Test) : Option Relief := do
  let p ← figures ((base b v).map Report.title)
  let z := figures ((assess b f ns v).map Report.title)
  return ⟨b.x.m.next,b.x.m.old,p.1,z.map Prod.snd⟩

end Dogma.Cession.Exchange.Bank.Receipts
