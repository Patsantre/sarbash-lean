import Dogma.ChannelGuarantee
import Dogma.Distinct





set_option autoImplicit false
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.NoticeLedger

structure Letter where
  key : Nat
  msg : Message
  deriving DecidableEq, Repr



def post (x : Letter) := {x with msg := {x.msg with got := none}}

def entries : Trigger → List Letter → List Letter
  | .dispatch, xs => xs.map post
  | .delivery, xs => xs.filter (fun x => x.msg.got.isSome)

structure Paper where
  number : Nat
  entry : Letter
  deriving DecidableEq, Repr

structure Copy where
  scope : Scope
  index : List Nat
  papers : List Paper
  denies : Bool := false
  deriving DecidableEq, Repr

structure File where
  cut : Moment
  observed : List Letter
  outgoing : Copy
  incoming : Copy
  deriving DecidableEq, Repr

def File.packet (f : File) (xs : List Letter) : Packet :=
  ⟨f.cut, f.outgoing.scope, f.incoming.scope, xs.map Letter.msg⟩

def File.raw (f : File) := f.packet f.observed

def File.copy (f : File) : Trigger → Copy
  | .dispatch => f.outgoing
  | .delivery => f.incoming

def Copy.numbers (c : Copy) := c.papers.map Paper.number
def Copy.rows (c : Copy) := c.papers.map Paper.entry



def missing (c : Copy) := c.index.filter fun n => decide (n ∉ c.numbers)
def omitted (c : Copy) (xs : List Letter) := xs.filter fun x => decide (x ∉ c.rows)
def Gap (c : Copy) (xs : List Letter) :=
  (∃ n ∈ c.index, n ∉ c.numbers) ∨ (∃ x ∈ xs, x ∉ c.rows)

def gap (c : Copy) (xs : List Letter) := !(missing c).isEmpty || !(omitted c xs).isEmpty

theorem gap_iff (c xs) : gap c xs=true ↔ Gap c xs := by
  have nonempty {α : Type} (ls : List α) : (!ls.isEmpty)=true ↔ ∃ a, a ∈ ls := by
    cases ls <;> simp [List.isEmpty]
    exact ⟨_,.inl rfl⟩
  simp only [gap,Bool.or_eq_true,nonempty,missing,omitted,List.mem_filter,
    decide_eq_true_eq,Gap]

def subset {α : Type} [DecidableEq α] (xs ys : List α) :=
  xs.all fun x => decide (x ∈ ys)

theorem subset_iff {α : Type} [DecidableEq α] (xs ys : List α) :
    subset xs ys=true ↔ ∀ x ∈ xs, x ∈ ys := by
  simp [subset,List.all_eq_true]

def Faithful (c : Copy) (xs : List Letter) :=
  Many.Distinct c.index ∧ Many.Distinct c.numbers ∧
  (∀ n ∈ c.numbers, n ∈ c.index) ∧ (∀ x ∈ c.rows, x ∈ xs) ∧
  (c.denies=true → xs=[]) ∧ c.scope.expired≠.conflict ∧
  c.scope.exhaustive≠.conflict ∧ (c.scope.exhaustive=.no ↔ Gap c xs)

def verify (c : Copy) (xs : List Letter) :=
  Many.distinct c.index && Many.distinct c.numbers &&
  subset c.numbers c.index && subset c.rows xs &&
  (!c.denies || xs.isEmpty) && c.scope.expired != .conflict &&
  c.scope.exhaustive != .conflict && ((c.scope.exhaustive == .no) == gap c xs)

theorem verify_iff (c xs) : verify c xs=true ↔ Faithful c xs := by
  have neg : (!c.denies || xs.isEmpty)=true ↔ (c.denies=true → xs=[]) := by
    cases c.denies <;> cases xs <;> simp [List.isEmpty]
  have agree : ((c.scope.exhaustive == .no) == gap c xs)=true ↔
      (c.scope.exhaustive=.no ↔ Gap c xs) := by
    rw [beq_iff_eq,Bool.eq_iff_iff,beq_iff_eq,gap_iff]
  simp only [verify,Faithful,Bool.and_eq_true,Many.distinct_iff,subset_iff,
    neg,bne_iff_ne,agree,and_assoc]

theorem closed {c xs} (h : Faithful c xs) (seal : c.scope.exhaustive=.yes) :
    (∀ n, n ∈ c.index ↔ n ∈ c.numbers) ∧ (∀ x, x ∈ xs ↔ x ∈ c.rows) := by
  have intact : ¬ Gap c xs := fun g => by
    have bad := h.2.2.2.2.2.2.2.mpr g
    rw [seal] at bad
    contradiction
  exact ⟨fun n => ⟨fun p => by
    apply Decidable.byContradiction
    intro d
    exact intact (.inl ⟨n,p,d⟩),h.2.2.1 n⟩,fun x => ⟨fun p => by
    apply Decidable.byContradiction
    intro d
    exact intact (.inr ⟨x,p,d⟩),h.2.2.2.1 x⟩⟩

def times (xs : List Letter) := xs.bind fun x =>
  x.msg.sent.time :: (x.msg.got.toList.map Stamp.time)

def Dated (cut : Moment) (xs : List Letter) :=
  Many.Distinct (xs.map Letter.key) ∧ Many.Distinct (times xs) ∧
  ∀ t ∈ times xs, t.through cut=true

def dated (cut : Moment) (xs : List Letter) :=
  Many.distinct (xs.map Letter.key) && Many.distinct (times xs) &&
  (times xs).all (fun t => t.through cut)

theorem dated_iff (cut xs) : dated cut xs=true ↔ Dated cut xs := by
  simp only [dated,Dated,Bool.and_eq_true,Many.distinct_iff,List.all_eq_true,and_assoc]

def Valid (f : File) :=
  Dated f.cut f.observed ∧ ∀ v, Faithful (f.copy v) (entries v f.observed)

def audit (f : File) :=
  dated f.cut f.observed && verify f.outgoing (entries .dispatch f.observed) &&
  verify f.incoming (entries .delivery f.observed)

theorem audit_iff (f) : audit f=true ↔ Valid f := by
  simp only [audit,Valid,Bool.and_eq_true,dated_iff,verify_iff,and_assoc]
  exact and_congr_right' ⟨fun ⟨a,b⟩ v => by cases v; exact a; exact b,
    fun h => ⟨h .dispatch,h .delivery⟩⟩

theorem receiptNeedsPost {f} (h : Valid f) {x} (p : x ∈ f.incoming.rows) :
    post x ∈ entries .dispatch f.observed ∧ f.outgoing.denies=false ∧
    (f.outgoing.scope.exhaustive=.yes → post x ∈ f.outgoing.rows) ∧
    (post x ∉ f.outgoing.rows → f.outgoing.scope.exhaustive=.no) := by
  have m := (h.2 .delivery).2.2.2.1 x p
  have sent : post x ∈ entries .dispatch f.observed :=
    List.mem_map_of_mem post (List.mem_filter.mp m).1
  have a : Faithful f.outgoing (entries .dispatch f.observed) := h.2 .dispatch
  refine ⟨sent,?_,fun seal => ((closed a seal).2 _).mp sent,
    fun n => a.2.2.2.2.2.2.2.mpr (.inr ⟨_,sent,n⟩)⟩
  apply Bool.eq_false_iff.mpr
  intro d
  rw [a.2.2.2.2.1 d] at sent
  contradiction



def occurrence (c : Copy) (xs : List Letter) : Evidence :=
  if !xs.isEmpty then .yes
  else if c.denies || c.scope.exhaustive == .yes then .no else .unknown

theorem occurrence_iff (c xs) :
    (occurrence c xs=.yes ↔ ∃ x, x ∈ xs) ∧
    (occurrence c xs=.no ↔ xs=[] ∧ (c.denies=true ∨ c.scope.exhaustive=.yes)) ∧
    (occurrence c xs=.unknown ↔ xs=[] ∧ c.denies=false ∧ c.scope.exhaustive≠.yes) := by
  cases xs <;> cases h : c.denies <;> cases e : c.scope.exhaustive <;>
    simp [occurrence,List.isEmpty,h,e] <;> exact ⟨_,.inl rfl⟩

structure Facts where
  occurred : Evidence
  lost : List Nat
  outside : List Letter
  deriving Repr, DecidableEq

def facts (f : File) (v : Trigger) : Facts :=
  let c := f.copy v
  let xs := entries v f.observed
  ⟨occurrence c xs,missing c,omitted c xs⟩

end Dogma.Repeat.Immediate.SeriesLink.Inbox.NoticeLedger
