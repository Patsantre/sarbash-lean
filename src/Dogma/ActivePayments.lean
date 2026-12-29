import Dogma.FirstClaim




set_option autoImplicit false
namespace Dogma.Plural.Active

inductive Effect where | fixed | acceptance
  deriving Repr, DecidableEq

def effect (u : Effect) (p : Person) : Address → Option Bool
  | .choice => some true
  | .only k => some (u == .acceptance || p == k)
  | .contested => if u == .acceptance then some true else none

theorem effect_iff (u : Effect) (p : Person) (slot : Address) :
    effect u p slot = some true ↔ u = .acceptance ∨ slot = .choice ∨ slot = .only p := by
  cases slot <;> cases u <;> simp [effect] <;> exact eq_comm

abbrev Wire := Item Delivery
structure Tape where
  demands : List Letter
  handovers : List Wire
  deriving Repr, DecidableEq

def debtor (a : FileAt) := a.debt.file.group.payers.one
def proper (a : FileAt) (x : Wire) :=
  let f := a.debt.file
  external f (debtor a) x.what.recipient && (f.route (debtor a) x.what.recipient).direct x &&
    (!(wholeThing a.debt) || x.what.units == f.face)

def after (t : Moment) : Moment := ⟨t.day,t.pos+1⟩

theorem by_now (x t : Moment) : x.earlier (after t) = x.through t := by
  apply Bool.eq_iff_iff.mpr
  simp only [Moment.before_iff,after,Moment.through_iff]
  omega



def scope (a : FileAt) (r : Tape) (cut : Moment) : Tape :=
  ⟨r.demands.filter (live a (debtor a) (after cut)),
    (Trace.snapshot r.handovers a.debt.file.deal cut).filter (fun x => x.what.forKey == a.debt.file.key)⟩

theorem scope_iff (a r t e x) :
    (e ∈ (scope a r t).demands ↔ e ∈ r.demands ∧ live a (debtor a) (after t) e = true) ∧
    (x ∈ (scope a r t).handovers ↔ x ∈ r.handovers ∧ x.deal = a.debt.file.deal ∧
      x.time.through t = true ∧ x.what.forKey = a.debt.file.key) := by
  simp [scope,List.mem_filter,Trace.snapshot,and_assoc]

def coherent (a : FileAt) (r : Tape) :=
  active a.debt && a.debt.file.group.payers.others.isEmpty &&
    ceiling a.debt (debtor a) a.debt.file.group.holders.one == some a.debt.file.face &&
    Many.distinct (r.demands.map Item.uid ++ r.handovers.map Item.uid) &&
    Trace.ordered r.handovers && r.handovers.all (proper a)

def Coherent (a : FileAt) (r : Tape) :=
  active a.debt = true ∧ a.debt.file.group.payers.others = [] ∧
    ceiling a.debt (debtor a) a.debt.file.group.holders.one = some a.debt.file.face ∧
    Many.Distinct (r.demands.map Item.uid ++ r.handovers.map Item.uid) ∧
    Trace.Admissible r.handovers ∧ ∀ x ∈ r.handovers,
      (debtor a ∈ a.debt.file.group.payers.ids ∧ x.what.recipient ∈ a.debt.file.group.holders.ids) ∧
      Qualifies (a.debt.file.route (debtor a) x.what.recipient) x ∧
      ((wholeThing a.debt) = false ∨ x.what.units = a.debt.file.face)

theorem coherent_iff (a : FileAt) (r : Tape) :
    coherent a r = true ↔ Coherent a r := by
  have emp (xs : List Person) : xs.isEmpty = true ↔ xs = [] := by cases xs <;> simp [List.isEmpty]
  simp [coherent,Coherent,Many.distinct_iff,Trace.ordered_iff,List.all_eq_true,emp,proper,
    endpoints,direct_iff,and_assoc]

def route (v : Priority) (a : FileAt) (ls : List Letter) (x : Wire) :=
  target v a (debtor a) x.time ls

def permission (u : Effect) (v : Priority) (a : FileAt) (ls : List Letter) (x : Wire) :=
  if ls.all (fun e => e.time != x.time) then effect u x.what.recipient (route v a ls x) else none

theorem permission_iff (u v a ls x b) :
    permission u v a ls x = some b ↔
      (∀ e ∈ ls, e.time ≠ x.time) ∧ effect u x.what.recipient (route v a ls x) = some b := by
  simp only [permission,List.all_eq_true,bne_iff_ne]
  split
  · next h => exact ⟨fun e => ⟨h,e⟩,fun e => e.2⟩
  · next h => exact ⟨(fun e => by cases e),fun e => False.elim (h e.1)⟩

def update (u : Effect) (v : Priority) (a : FileAt) (ls : List Letter)
    (z : Passive.Book) (x : Wire) := do
  if z.due = 0 then some {z with excess:=z.excess + x.what.units} else
    let accepted ← permission u v a ls x
    if accepted then some (Passive.credit z x.what.recipient x.what.units)
    else some {z with excess:=z.excess + x.what.units}

def Next (u : Effect) (v : Priority) (a : FileAt) (ls : List Letter)
    (z : Passive.Book) (x : Wire) (y : Passive.Book) :=
  (0 < z.due ∧ permission u v a ls x = some true ∧
    y = Passive.credit z x.what.recipient x.what.units) ∨
  ((z.due = 0 ∨ permission u v a ls x = some false) ∧
    y = {z with excess:=z.excess + x.what.units})

theorem update_iff (u : Effect) (v : Priority) (a : FileAt) (ls : List Letter)
    (z : Passive.Book) (x : Wire) (y : Passive.Book) :
    update u v a ls z x = some y ↔ Next u v a ls z x y := by
  by_cases h : z.due = 0
  · simp [update,Next,h];exact eq_comm
  have pos := Nat.pos_of_ne_zero h
  cases e : permission u v a ls x with
  | none => simp [update,h,Next,e,bind,Option.bind]
  | some b => cases b <;> simp [update,h,Next,pos,e,bind,Option.bind] <;> exact eq_comm

def walk (u : Effect) (v : Priority) (a : FileAt) (ls : List Letter)
    (z : Passive.Book) : List Wire → Option Passive.Book
  | [] => some z
  | x::xs => (update u v a ls z x).bind (fun y => walk u v a ls y xs)

inductive Moves (u : Effect) (v : Priority) (a : FileAt) (ls : List Letter) :
    Passive.Book → List Wire → Passive.Book → Prop
  | done (z) : Moves u v a ls z [] z
  | step {z x y xs out} (h : Next u v a ls z x y) (rest : Moves u v a ls y xs out) :
      Moves u v a ls z (x::xs) out

theorem walk_iff (u : Effect) (v : Priority) (a : FileAt) (ls : List Letter)
    (z : Passive.Book) (xs : List Wire) (out : Passive.Book) :
    walk u v a ls z xs = some out ↔ Moves u v a ls z xs out := by
  constructor
  · induction xs generalizing z with
    | nil => simp [walk]; rintro rfl; exact .done _
    | cons x xs ih =>
      rw [walk,Option.bind_eq_some]
      rintro ⟨y,h,k⟩; exact .step ((update_iff ..).mp h) (ih y k)
  · intro h
    induction h with
    | done => rfl
    | step h _ ih => exact Option.bind_eq_some.mpr ⟨_,(update_iff ..).mpr h,ih⟩

def start (a : FileAt) : Passive.Book := ⟨a.debt.file.face,[],0⟩
def evaluate (u : Effect) (v : Priority) (a : FileAt) (r : Tape) (cut : Moment) :=
  if coherent a (scope a r cut) then
    walk u v a (scope a r cut).demands (start a) (scope a r cut).handovers
  else none
theorem evaluate_iff (u : Effect) (v : Priority) (a : FileAt) (r : Tape) (cut : Moment)
    (out : Passive.Book) :
    evaluate u v a r cut = some out ↔ Coherent a (scope a r cut) ∧
      Moves u v a (scope a r cut).demands (start a) (scope a r cut).handovers out := by
  simp only [evaluate,←coherent_iff,←walk_iff]
  cases coherent a (scope a r cut) <;> simp




theorem everyCeiling (u v a r t z) (h : evaluate u v a r t = some z) :
    ∀ k ∈ a.debt.file.group.holders.ids, ceiling a.debt (debtor a) k=some a.debt.file.face := by
  have g := ((evaluate_iff ..).mp h).1.2.2.1
  exact fun k m => all_rights _ _ _ k _ g m

end Dogma.Plural.Active
