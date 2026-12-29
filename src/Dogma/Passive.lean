import Dogma.JointQuestions



set_option autoImplicit false
namespace Dogma.Plural.Passive
open JointDuty

structure Debt where
  file : File
  why : Reasons
  deriving Repr, DecidableEq

def ready (b : Debt) :=
  determined b.file .payers b.why && b.file.group.holders.others.isEmpty &&
    !b.why.indivisible

def Ready (b : Debt) :=
  Frame b.file ∧ (∃ p ∈ b.file.group.payers.ids, ∃ q ∈ b.file.group.payers.ids, p ≠ q) ∧
    Supported b.why ∧ b.file.group.holders.others = [] ∧ b.why.indivisible = false

theorem ready_iff (b : Debt) : ready b = true ↔ Ready b := by
  have emp (xs : List Person) : xs.isEmpty = true ↔ xs = [] := by cases xs <;> simp [List.isEmpty]
  simp [ready,Ready,determined_iff,File.side,emp,and_assoc]

def demand (b : Debt) (available : Nat) (ps : List Person) (amount : Nat) :=
  ready b && !ps.isEmpty && Many.distinct ps && ps.all b.file.group.payers.member &&
    decide (0 < amount ∧ amount ≤ available)

def Available (b : Debt) (r : Nat) (ps : List Person) (n : Nat) :=
  Ready b ∧ ps ≠ [] ∧ Many.Distinct ps ∧
    (∀ p ∈ ps, p ∈ b.file.group.payers.ids) ∧ 0 < n ∧ n ≤ r

theorem demand_iff (b : Debt) (r : Nat) (ps : List Person) (n : Nat) :
    demand b r ps n = true ↔ Available b r ps n := by
  cases ps <;> simp [demand,Available,ready_iff,List.all_eq_true,
    Many.distinct_iff,Parties.member_iff,and_assoc,List.isEmpty]

theorem every (b : Debt) (r p n : Nat) (ok : Ready b) (member : p ∈ b.file.group.payers.ids) :
    demand b r [p] n = true ↔ 0 < n ∧ n ≤ r := by
  simp [demand,Many.distinct,Parties.member_iff,member,ready_iff,ok,List.isEmpty]

theorem all_group (b : Debt) (r n : Nat) (ok : Ready b) :
    demand b r b.file.group.payers.ids n = true ↔ 0 < n ∧ n ≤ r := by
  have distinct := ok.1.1
  simp [demand_iff,Available,ok,distinct,show b.file.group.payers.ids ≠ [] by simp [Parties.Side.ids]]

inductive Act where
  | demand (fromHolder : Person) (targets : List Person) (amount : Nat)
  | judgment (against : Person) (amount : Nat)
  | paid (payer recipient : Person) (kind : Object) (amount : Nat)
  deriving Repr, DecidableEq

structure Record where
  which : Key
  act : Act
  deriving Repr, DecidableEq

abbrev Step := Item Record

structure Book where
  due : Nat
  credits : Table := []
  excess : Nat := 0
  deriving Repr, DecidableEq

def start (b : Debt) : Book := ⟨b.file.face,[],0⟩

def event (b : Debt) (e : Step) :=
  if e.deal == b.file.deal && e.what.which == b.file.key then
    match e.what.act with
    | .paid p k o n =>
      if external b.file p k && o == b.file.object && decide (0 < n) then some (p,n) else none
    | _ => none
  else none

def Posted (b : Debt) (e : Step) (p n : Nat) :=
  e.deal = b.file.deal ∧ e.what.which = b.file.key ∧ p ∈ b.file.group.payers.ids ∧
    (∃ k ∈ b.file.group.holders.ids, e.what.act = .paid p k b.file.object n) ∧ 0 < n

theorem event_iff (b : Debt) (e : Step) (p n : Nat) :
    event b e = some (p,n) ↔ Posted b e p n := by
  cases h : e.what.act <;> simp [event,h,Posted,← Parties.member_iff,external,and_assoc]
  all_goals
    repeat' first | split
    all_goals simp_all [and_assoc]
  rename_i payer recipient kind amount _l m
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨m.1,⟨recipient,m.2.1,rfl,rfl,rfl⟩,m.2.2.2⟩
  · rintro ⟨_,⟨_,_,a,_,c⟩,_⟩; exact ⟨a,c⟩


def credit (z : Book) (p n : Nat) : Book :=
  ⟨z.due-n,(p,min z.due n)::z.credits,z.excess + (n-z.due)⟩

def applyOne (b : Debt) (z : Book) (e : Step) :=
  match event b e with
  | some (p,n) => credit z p n
  | none => z

def paid (b : Debt) (e : Step) := ((event b e).map Prod.snd).getD 0

def received (b : Debt) : List Step → Nat
  | [] => 0
  | e::es => paid b e + received b es

def process (b : Debt) (z : Book) : List Step → Book
  | [] => z
  | e::es => process b (applyOne b z e) es

theorem one (b : Debt) (z : Book) (e : Step) :
    let y := applyOne b z e
    y.due = z.due - paid b e ∧ y.due + sum y.credits = z.due + sum z.credits ∧
    sum y.credits + y.excess = sum z.credits + z.excess + paid b e := by
  simp only [applyOne,paid]
  cases event b e with
  | none => simp
  | some x => cases x; simp [credit,sum]; omega

theorem conserved (b : Debt) (es : List Step) (z : Book) :
    let y := process b z es
    y.due = z.due - received b es ∧ y.due + sum y.credits = z.due + sum z.credits ∧
    sum y.credits + y.excess = sum z.credits + z.excess + received b es := by
  induction es generalizing z with
  | nil => simp [process,received]
  | cons e es ih =>
    have h := ih (applyOne b z e)
    have w := one b z e
    simp only [process,received] at *
    omega

theorem split_run (b : Debt) (z : Book) (es ys : List Step) :
    process b z (es ++ ys) = process b (process b z es) ys := by
  induction es generalizing z with
  | nil => rfl
  | cons e es ih => simp [process,ih]

theorem never_more (b : Debt) (es : List Step) :
    sum (process b (start b) es).credits ≤ b.file.face ∧
      (process b (start b) es).due = b.file.face - received b es := by
  have h := conserved b es (start b)
  simp only [start,sum] at *
  omega

end Dogma.Plural.Passive
