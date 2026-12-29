import Dogma.ElectionCases
import Dogma.EventKeys




set_option autoImplicit false
namespace Dogma.Alternative.Buyer

def lower : Act := ⟨.doAct,.right 1,1⟩
def fixDefect : Act := ⟨.doAct,.work 2,1⟩
def refund : Act := ⟨.doAct,.right 3,1⟩
def original : Act := ⟨.doAct,.thing 4,1⟩
def remedies : Case :=
  {bake with acts:=[lower,fixDefect,refund],grantTo:=some ⟨.law,.creditor⟩,fromTime:=⟨5,1⟩,deadline:=⟨30,0⟩,basis:=.derived 475}

structure Expense where
  defect : Key
  payer : Person
  units : Nat
  deriving Repr, DecidableEq

structure File where
  price : Nat
  reduction : Nat
  reasonableBy : Moment
  invoices : List (Item Expense)
  deriving Repr, DecidableEq

def recoverable (a : Case) (t : Moment) (e : Item Expense) :=
  e.deal == a.deal && e.what.defect == a.debt && e.what.payer == a.k &&
    e.time.inside a.fromTime t

def total (a : Case) (t : Moment) : List (Item Expense) → Nat
  | [] => 0
  | e::es => (if recoverable a t e then e.what.units else 0) + total a t es

def Proper (a : Case) (t : Moment) (e : Item Expense) :=
  e.deal = a.deal ∧ e.what.defect = a.debt ∧ e.what.payer = a.k ∧
    a.fromTime.through e.time = true ∧ e.time.through t = true

theorem recoverable_iff (a : Case) (t : Moment) (e : Item Expense) :
    recoverable a t e = true ↔ Proper a t e := by
  simp [recoverable,Proper,Moment.inside,and_assoc]

def Sum (a : Case) (t : Moment) (es : List (Item Expense)) :=
  ((es.filter (recoverable a t)).map (fun e => e.what.units)).foldr Nat.add 0

theorem total_eq (a : Case) (t : Moment) (es : List (Item Expense)) :
    total a t es = Sum a t es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [total,ih]
    cases h : recoverable a t e <;> simp [Sum,List.filter,h]

inductive Action where
  | deliver
  | price (reduction : Nat)
  | remove (byTime : Moment) (fee : Nat)
  | expenses (sum : Nat)
  | undecided
  deriving Repr, DecidableEq

def response (f : File) (x : Act) (choiceAt cut : Moment) : Option Action :=
  if x == lower then
    if f.reduction ≤ f.price then some (.price f.reduction) else none
  else if x == fixDefect then
    if choiceAt.earlier f.reasonableBy then some (.remove f.reasonableBy 0) else none
  else if x == refund && Trace.ordered f.invoices then
    some (.expenses (total remedies cut f.invoices))
  else none

theorem cases_iff (f : File) (x : Act) (choiceAt t : Moment) (z : Action) :
    response f x choiceAt t = some z ↔
      (x = lower ∧ f.reduction ≤ f.price ∧ z = .price f.reduction) ∨
      (x = fixDefect ∧ choiceAt.earlier f.reasonableBy = true ∧ z = .remove f.reasonableBy 0) ∨
      (x = refund ∧ Trace.Admissible f.invoices ∧ z = .expenses (Sum remedies t f.invoices)) := by
  by_cases a : x = lower
  · subst x
    simp [response,total_eq,lower,fixDefect,refund]
    exact fun _ => eq_comm
  by_cases b : x = fixDefect
  · subst x; cases g : choiceAt.earlier f.reasonableBy <;>
      simp [response,lower,fixDefect,refund,g,eq_comm (a:=z)]
  simp [response,a,b,total_eq,Trace.ordered_iff]
  rw [and_assoc]
  exact and_congr_right' (and_congr_right' eq_comm)

inductive Stage where | before | defective
  deriving Repr, DecidableEq





def choose (f : File) (stage : Stage) (xs : List Event) (t : Moment) : Option Action :=
  match stage with
  | .before => some .deliver
  | .defective =>
    if Trace.ordered f.invoices && EventKeys.disjoint xs f.invoices then
      match state {} remedies t xs with
      | none => none
      | some (.free _) => some .undecided
      | some (.fixed e) => if e.what.actor=remedies.k then response f e.what.act e.time t else none
    else none

theorem remedy_iff (f : File) (xs : List Event) (t : Moment) (z : Action)
    (h : z ≠ .undecided) :
    choose f .defective xs t = some z ↔
      Trace.Admissible f.invoices ∧ (∀ x ∈ xs, ∀ y ∈ f.invoices, x.uid≠y.uid) ∧
      ∃ x, Well remedies t xs ∧ Decisive {} remedies t xs x ∧ x.what.actor=remedies.k ∧ response f x.what.act x.time t = some z := by
  have eq : (∃ x, Well remedies t xs ∧ Decisive {} remedies t xs x ∧ x.what.actor=remedies.k ∧ response f x.what.act x.time t = some z) ↔
      ∃ x, state {} remedies t xs=some (.fixed x) ∧ x.what.actor=remedies.k ∧ response f x.what.act x.time t = some z := by
    simp only [fixed_iff,and_assoc]
  rw [eq,← Trace.ordered_iff,← EventKeys.disjoint_iff,← and_assoc,← Bool.and_eq_true]
  unfold choose
  cases (Trace.ordered f.invoices && EventKeys.disjoint xs f.invoices) <;> simp
  cases state {} remedies t xs with
  | none => simp
  | some s => cases s with
    | free => simp [Ne.symm h]
    | fixed x => by_cases k : x.what.actor=remedies.k <;> simp [k]

def bill (n p i : Nat) : Item Expense := ⟨i,17,⟨6,i⟩,⟨17,p,n⟩⟩
def sample (n : Nat) : File := ⟨100,15,⟨25,0⟩,[bill n 20 11]⟩
def lateCut : Moment := ⟨20,0⟩
def decode : Nat → Act | 1 => lower | 2 => fixDefect | 3 => refund | _ => original
def first (arrived author action : Nat) :=
  letter 1 (if author == 1 then 20 else 30) 10 (decode action) ⟨8,0⟩
    (if arrived == 1 then some ⟨8,1⟩ else none)
def later := oral 2 20 10 fixDefect 9 1

def act : Action → Nat
  | .deliver | .remove _ _ => 1
  | _ => 0
def amount : Action → Nat
  | .price n | .expenses n => n
  | _ => 0
def originalQuestion (defective author action arrived : Nat) :=
  (choose (sample 22) (if defective == 1 then .defective else .before)
    [first arrived author action] lateCut).map act
def secondQuestion (notice author initial change : Nat) :=
  (choose (sample 22) .defective
    ([first notice author initial] ++ if change == 1 then [later] else []) lateCut).map amount

theorem purchaser :
    choose (sample 10) .before [first 1 1 3] lateCut = some .deliver ∧
    choose (sample 10) .defective [first 1 1 3] lateCut = some (.expenses 10) ∧
    choose {sample 10 with invoices:=[bill 10 20 11,bill 8 10 12,bill 1 21 13]}
      .defective [first 1 1 3,later] lateCut = some (.expenses 10) ∧
    choose {sample 10 with invoices:=[bill 10 20 1]} .defective [first 1 1 3] lateCut=none ∧
    choose {sample 10 with invoices:=[bill 10 20 11,bill 10 20 11]}
      .defective [first 1 1 3] lateCut = none ∧
    choose (sample 10) .defective [first 1 1 1,later] lateCut = some (.price 15) ∧
    choose (sample 10) .defective [first 0 1 1,later] lateCut = some (.remove ⟨25,0⟩ 0) ∧
    choose (sample 10) .defective [first 1 0 1] lateCut = some .undecided ∧
    choose (sample 10) .defective [first 1 1 1,{later with time:=⟨8,1⟩}] lateCut = none ∧
    secondQuestion 1 1 3 1 = some 22 ∧ secondQuestion 1 1 4 1 = some 0 := by
  repeat' first | apply And.intro | rfl

end Dogma.Alternative.Buyer
