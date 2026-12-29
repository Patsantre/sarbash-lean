import Dogma.Alternative



set_option autoImplicit false
namespace Dogma.Alternative

inductive Counting where | sent | reached
  deriving Repr, DecidableEq
inductive Reversion where | performance | expression
  deriving Repr, DecidableEq

structure View where
  reading : Reading := .citation
  count : Counting := .reached
  after : Reversion := .performance
  checkAtSending : Bool := false
  deriving Repr, DecidableEq

structure Letter where
  toWhom : Person
  bothNotified : Bool
  sent : Moment
  arrival : Option Moment
  deriving Repr, DecidableEq

inductive Way where
  | written (l : Letter)
  | oral (toWhom : Person) (both : Bool)
  | conduct (delivery : Delivery)
  deriving Repr, DecidableEq

structure Step where
  debt : Key
  actor : Person
  act : Act
  way : Way
  deriving Repr, DecidableEq

abbrev Event := Item Step

def target (a : Case) (sender receiver : Person) (both : Bool) :=
  if sender == a.d then receiver == a.k
  else if sender == a.k then receiver == a.d
  else both && (receiver == a.d || receiver == a.k)

def Target (a : Case) (sender receiver : Person) (both : Bool) :=
  (sender = a.d ∧ receiver = a.k) ∨
  (sender ≠ a.d ∧ sender = a.k ∧ receiver = a.d) ∨
  (sender ≠ a.d ∧ sender ≠ a.k ∧ both = true ∧ (receiver = a.d ∨ receiver = a.k))

theorem target_iff (a : Case) (s r : Person) (both : Bool) :
    target a s r both = true ↔ Target a s r both := by
  by_cases h : s = a.d <;> by_cases g : s = a.k <;> simp [target,Target,h,g]
  split <;> simp_all

def said (v : View) (a : Case) (x : Event) :=
  x.time.through a.deadline || x.what.actor != a.d || v.after == .expression

def delivery (x : Event) (d : Delivery) : Item Delivery := ⟨x.uid,x.deal,x.time,d⟩



def coherent (x : Event) :=
  match x.what.way with
  | .written l => l.arrival.all l.sent.through
  | _ => true

def sentBy (v : View) (a : Case) (x : Event) (l : Letter) :=
  !v.checkAtSending || x.what.actor==beforeChoice v.reading a l.sent

theorem sentBy_iff (v a x l) :
    sentBy v a x l=true ↔
      (v.checkAtSending=true → x.what.actor=beforeChoice v.reading a l.sent) := by
  cases h : v.checkAtSending <;> simp [sentBy,h]

def form (v : View) (a : Case) (x : Event) :=
  match x.what.way with
  | .written l =>
    coherent x && sentBy v a x l &&
      said v a x && target a x.what.actor l.toWhom l.bothNotified &&
      l.sent.inside a.fromTime x.time &&
      (if v.count == Counting.sent then l.sent == x.time else l.arrival == some x.time)
  | .oral who both => said v a x && target a x.what.actor who both
  | .conduct d =>
    x.what.actor == a.d && (owes a x.what.act).direct (delivery x d) &&
    d.units == x.what.act.units

def Speech (v : View) (a : Case) (x : Event) :=
  x.time.through a.deadline = true ∨ x.what.actor ≠ a.d ∨ v.after = .expression

def Expressed (v : View) (a : Case) (x : Event) :=
  match x.what.way with
  | .written l =>
    coherent x=true ∧
    (v.checkAtSending=true → x.what.actor=beforeChoice v.reading a l.sent) ∧
    Speech v a x ∧ Target a x.what.actor l.toWhom l.bothNotified ∧
    a.fromTime.through l.sent = true ∧ l.sent.through x.time = true ∧
    ((v.count = Counting.sent ∧ l.sent = x.time) ∨ (v.count = Counting.reached ∧ l.arrival = some x.time))
  | .oral who both => Speech v a x ∧ Target a x.what.actor who both
  | .conduct d =>
    x.what.actor = a.d ∧ Qualifies (owes a x.what.act) (delivery x d) ∧
    d.units = x.what.act.units

theorem form_iff (v : View) (a : Case) (x : Event) : form v a x = true ↔ Expressed v a x := by
  unfold form Expressed
  have h : said v a x = true ↔ Speech v a x := by simp [said,Speech,or_assoc]
  cases x.what.way <;> cases g : v.count <;>
    simp [direct_iff,target_iff,sentBy_iff,h,Moment.inside,g,and_assoc]

def can (v : View) (a : Case) (cut : Moment) (x : Event) :=
  x.deal == a.deal && x.what.debt == a.debt && x.time.inside a.fromTime cut &&
    x.what.actor == beforeChoice v.reading a x.time && choice a 1 [x.what.act] && form v a x

def Effective (v : View) (a : Case) (cut : Moment) (x : Event) :=
  x.deal = a.deal ∧ x.what.debt = a.debt ∧ a.fromTime.through x.time = true ∧
    x.time.through cut = true ∧ x.what.actor = beforeChoice v.reading a x.time ∧
    Admissible a ∧ x.what.act ∈ a.acts ∧ Expressed v a x

theorem can_iff (v : View) (a : Case) (cut : Moment) (x : Event) :
    can v a cut x = true ↔ Effective v a cut x := by
  simp [can,Effective,Moment.inside,one,form_iff,and_assoc]

inductive State where
  | free (who : Person)
  | fixed (byAct : Event)
  deriving Repr, DecidableEq

def state (v : View) (a : Case) (cut : Moment) (xs : List Event) : Option State :=
  if a.suitable && a.fromTime.through cut && Trace.ordered xs && xs.all coherent then
    match xs.find? (can v a cut) with
    | some x => some (.fixed x)
    | none => some (.free (beforeChoice v.reading a cut))
  else none

def Well (a : Case) (cut : Moment) (xs : List Event) :=
  Admissible a ∧ a.fromTime.through cut = true ∧ Trace.Admissible xs ∧ xs.all coherent=true

def Decisive (v : View) (a : Case) (cut : Moment) (xs : List Event) (x : Event) :=
  x ∈ xs ∧ Effective v a cut x ∧
  ∀ y ∈ xs, Effective v a cut y → x.time.through y.time = true

theorem first_iff (v : View) (a : Case) (cut : Moment) (xs : List Event) (x : Event)
    (h : Trace.Admissible xs) :
    xs.find? (can v a cut) = some x ↔ Decisive v a cut xs x := by
  simp only [Trace.earliest _ _ _ h,Trace.First,Decisive,can_iff]

theorem fixed_iff (v : View) (a : Case) (cut : Moment) (xs : List Event) (x : Event) :
    state v a cut xs = some (.fixed x) ↔ Well a cut xs ∧ Decisive v a cut xs x := by
  have g : (a.suitable && a.fromTime.through cut && Trace.ordered xs && xs.all coherent) = true ↔
      Well a cut xs := by simp [Well,suitable_iff,Trace.ordered_iff,and_assoc]
  unfold state
  split
  · next h =>
    have w := g.mp h
    rw [← first_iff _ _ _ _ _ w.2.2.1]
    cases xs.find? (can v a cut) <;> simp [w]
  · next h => simp [mt g.mpr h]

theorem free_iff (v : View) (a : Case) (cut : Moment) (xs : List Event) (p : Person) :
    state v a cut xs = some (.free p) ↔ Well a cut xs ∧
      (∀ x ∈ xs, ¬ Effective v a cut x) ∧ beforeChoice v.reading a cut = p := by
  have g : (a.suitable && a.fromTime.through cut && Trace.ordered xs && xs.all coherent) = true ↔
      Well a cut xs := by simp [Well,suitable_iff,Trace.ordered_iff,and_assoc]
  have k : xs.find? (can v a cut) = none ↔ ∀ x ∈ xs, ¬ Effective v a cut x := by
    simp [Trace.missing,can_iff]
  unfold state
  rw [← k]
  split
  · next h =>
    have w := g.mp h
    cases xs.find? (can v a cut) <;> simp [w]
  · next h => simp [mt g.mpr h]

end Dogma.Alternative
