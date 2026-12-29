import Dogma.ReturnAnchorMeasure




set_option autoImplicit false
namespace Dogma.ReturnAnchor.Pool
open One.History One.History.ReturnLog


def valid (f : File) : Bool :=
  let a := f.book.first
  let b := f.book.second
  let es := items (localBook f) .original
  Trace.ordered ((seen f.book).map Row.act) &&
  (seen f.book).all (fun r => r.act.deal != a.deal || (f.document r.act.uid).isSome) &&
  a.source == b.source && a.basis == .agreement && b.basis == .agreement &&
  a.conduct == .doAct && b.conduct == .doAct &&
  a.object == .right f.right && b.object == .money f.currency &&
  decide (0 < a.units ∧ 0 < b.units ∧ volume a f.book.cut es ≤ a.units ∧
    volume b f.book.cut es ≤ b.units)

def Shared (f : File) : Prop :=
  let a := f.book.first
  let b := f.book.second
  let es := items (localBook f) .original
  Trace.Admissible ((seen f.book).map Row.act) ∧
  (∀ r ∈ seen f.book, r.act.deal = a.deal → (f.document r.act.uid).isSome = true) ∧
  a.source = b.source ∧ a.basis = .agreement ∧ b.basis = .agreement ∧
  a.conduct = .doAct ∧ b.conduct = .doAct ∧
  a.object = .right f.right ∧ b.object = .money f.currency ∧
  0 < a.units ∧ 0 < b.units ∧ volume a f.book.cut es ≤ a.units ∧
  volume b f.book.cut es ≤ b.units

theorem valid_iff (f : File) : valid f = true ↔ Shared f := by
  have imp (x y : Deal) (p : Prop) : (¬ x = y ∨ p) ↔ (x = y → p) := by
    by_cases h : x = y <;> simp [h]
  simp [valid,Shared,Trace.ordered_iff,List.all_eq_true,imp,and_assoc]

theorem one (f : File) : Exchange f ↔ Shared f ∧ (rights f).length ≤ 1 := by
  simp only [Exchange,Shared,and_assoc]

abbrev Lines := List (Bond × Account)

def rows (f : File) : Option Lines :=
  if valid f then (statement (localBook f)).map fun xs =>
    xs.filter fun r => r.1.object == .right f.right
  else none

theorem previous (f : File) :
    entries f = if (rights f).length ≤ 1 then rows f else none := by
  have h : check f = true ↔ valid f = true ∧ (rights f).length ≤ 1 := by
    rw [check_iff,valid_iff,one]
  by_cases e : (rights f).length ≤ 1 <;> simp [entries,rows,h,e]


theorem listed (f : File) (b : Bond) (a : Account) :
    (∃ xs, rows f = some xs ∧ (b,a) ∈ xs) ↔
      Shared f ∧ Entry (localBook f) b a ∧ b.object = .right f.right := by
  unfold rows Entry
  rw [←valid_iff]
  cases valid f <;> cases statement (localBook f) <;> simp [List.mem_filter]

theorem everyLine (f xs) (h : rows f = some xs) (b a) (m : (b,a) ∈ xs) :
    a.extra = 0 ∧ a.credited + a.openAmount = b.units ∧
    a.credited = volume b (localBook f).cut (items (localBook f) .repayment) :=
  residue _ _ _ ((listed f b a).mp ⟨xs,h,m⟩).2.1

def total : Lines → Account
  | [] => ⟨0,0,0⟩
  | (_,a)::xs =>
    let t := total xs
    ⟨a.credited + t.credited,a.openAmount + t.openAmount,a.extra + t.extra⟩

theorem sumDue (xs : Lines) :
    (total xs).openAmount = 0 ↔ ∀ line ∈ xs, line.2.openAmount = 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rcases x with ⟨b,a⟩
    simp [total,Nat.add_eq_zero_iff,ih]




def report (v : Rule) (f : File) (p : Pledge) (q : Option Bool) :
    Option (Lines × Option Finding) :=
  (rows f).map fun xs =>
    (xs,if xs.isEmpty then none else some (resolve v f p q (total xs)))

theorem outcome (v f p q xs z) :
    report v f p q = some (xs,some z) ↔
    rows f = some xs ∧ xs ≠ [] ∧ Meaning v f p q (total xs) z := by
  rw [←resolve_iff]
  constructor
  · intro h
    obtain ⟨ys,e,a⟩ := Option.map_eq_some'.mp h
    have k := congrArg Prod.fst a
    change ys = xs at k
    subst ys
    cases xs <;> simp [List.isEmpty] at a
    exact ⟨e,by simp,a⟩
  · rintro ⟨e,n,rfl⟩
    cases xs with
    | nil => contradiction
    | cons _ _ => simp [report,e,List.isEmpty]

theorem covered (v f p q xs n) :
    report v f p q = some (xs,some (.covered n)) ↔
      rows f = some xs ∧ xs ≠ [] ∧ 0 < (total xs).openAmount ∧ Link v f p ∧
      q = some true ∧ BoundTo p f.book.second ∧ SameUnit f p ∧
      n ≤ (total xs).openAmount ∧ (∀ c, p.limit.cap = some c → n ≤ c) ∧
      (n = (total xs).openAmount ∨ p.limit.cap = some n) := by
  rw [outcome]
  rfl



theorem doubleCount (x y c : Nat) :
    min (x+y) c < min x c + min y c ↔
    0 < x ∧ 0 < y ∧ 0 < c ∧ c < x+y := by
  omega


theorem excess (v f p q b a d e n c)
    (h : report v f p q = some ([(b,a),(d,e)],some (.covered n)))
    (cap : p.limit.cap = some c) :
    n < min a.openAmount c + min e.openAmount c ↔
      0 < a.openAmount ∧ 0 < e.openAmount ∧ 0 < c ∧ c < a.openAmount + e.openAmount := by
  obtain ⟨_,_,_,_,_,_,_,u,k,edge⟩ := (covered ..).mp h
  have le := k c cap
  have eq : n = min (a.openAmount + e.openAmount) c := by
    simp [total,cap] at u edge
    omega
  rw [eq,doubleCount]

theorem settled (v f p q xs) :
    report v f p q = some (xs,some .discharged) ↔
      rows f = some xs ∧ xs ≠ [] ∧ ∀ line ∈ xs, line.2.openAmount = 0 := by
  rw [outcome,←sumDue]
  rfl

theorem single (v f p q b a) (h : entries f = some [(b,a)]) :
    report v f p q = some ([(b,a)],some (resolve v f p q a)) := by
  rw [previous] at h
  split at h
  · cases a
    rw [report,h]
    rfl
  · contradiction

end Dogma.ReturnAnchor.Pool
