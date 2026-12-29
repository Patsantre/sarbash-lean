import Dogma.DepositTrail
set_option autoImplicit false

namespace Dogma.Deposit

def asked : Move → Bool
  | .request _ => true
  | _ => false

def withdrawal : Move → Bool
  | .paid _ _ _ => true
  | _ => false

def payments (xs : Tape) := xs.filter (fun e => withdrawal e.what.move)

def prior (xs : Tape) (e : Step) := xs.filter (fun a => a.time.earlier e.time)

def authorizes (f : File) (xs : Tape) (e : Step) :=
  match e.what.move with
  | .paid .buyer _ _ => before xs e.time (fun a => asked a.what.move)
  | .paid .seller _ _ => permits f (prior xs e) && has (prior xs e) .arrives
  | _ => false

theorem request_iff (f : File) (xs : Tape) (e : Step) (o : Object) (n : Nat)
    (paid : e.what.move = .paid .buyer o n) :
    authorizes f xs e = true ↔ ∃ a ∈ xs, a.time.earlier e.time = true ∧
       ∃ key, a.what.move = .request key := by
  have step (m : Move) : asked m = true ↔ ∃ key, m = .request key := by cases m <;> simp [asked]
  simp [authorizes,paid,before_iff,step]

theorem property_iff (f : File) (xs : Tape) (e : Step) (o : Object) (n k : Nat)
    (paid : e.what.move = .paid .seller o n) (r : release f = .title k) :
    authorizes f xs e = true ↔
      (∃ a ∈ xs, a.time.earlier e.time = true ∧ a.what.move = .title k) ∧
      (∃ a ∈ xs, a.time.earlier e.time = true ∧ a.what.move = .arrives) := by
  simp [authorizes,paid,after_title f _ k r,has_iff,prior,List.mem_filter,and_assoc]

inductive Phase where
  | held | out (recipient : Payee)
  deriving Repr, DecidableEq

def classify (f : File) (xs : Tape) : List Step → Option Phase
  | [] => some .held
  | [e] => match e.what.move with
    | .paid who _ _ => if authorizes f xs e then some (.out who) else none
    | _ => none
  | _ => none

def Report (f : File) (xs : Tape) : Phase → Prop
  | .held => payments xs = []
  | .out k => ∃ e, payments xs = [e] ∧ (∃ o n, e.what.move = .paid k o n) ∧
      authorizes f xs e = true

theorem class_iff (f : File) (xs : Tape) (p : Phase) :
    classify f xs (payments xs) = some p ↔ Report f xs p := by
  cases p <;> unfold Report <;> cases payments xs with
  | nil => simp [classify]
  | cons e es =>
    cases es with
    | cons => simp [classify]
    | nil => cases h : e.what.move <;> cases w : authorizes f xs e <;> simp [classify,h,w]

def check (f : File) (d : Contribution) (xs : Tape) (t : Moment) : Option Phase :=
  let seen := part xs t
  if effect f d t && valid f d seen then classify f seen (payments seen) else none

def Accounted (f : File) (d : Contribution) (xs : Tape) (t : Moment) (p : Phase) :=
  Effective f d t ∧ Valid f d (part xs t) ∧ Report f (part xs t) p

theorem check_iff (f : File) (d : Contribution) (xs : Tape) (t : Moment) (p : Phase) :
    check f d xs t = some p ↔ Accounted f d xs t p := by
  simp only [check,Accounted,← effect_iff,← valid_iff,← class_iff]
  cases effect f d t <;> cases valid f d (part xs t) <;> simp

theorem two_debits (f : File) (d : Contribution) (xs : Tape) (t : Moment)
    (a b : Step) (rest : Tape) (h : payments (part xs t) = a :: b :: rest) :
    check f d xs t = none := by simp [check,h,classify]

theorem exclusive (f : File) (d : Contribution) (xs : Tape) (t : Moment) (a b : Phase)
    (x : Accounted f d xs t a) (y : Accounted f d xs t b) : a = b := by
  have u := (check_iff _ _ _ _ _).mpr x
  have v := (check_iff _ _ _ _ _).mpr y
  exact Option.some.inj (u.symm.trans v)

def Phase.restored : Phase → Bool | .out .buyer => true | _ => false
def settled (f : File) (p : Phase) := if p.restored then 0 else f.debt.units

theorem reversed_iff (f : File) (d : Contribution) (xs : Tape) (t : Moment) (p : Phase)
    (h : Accounted f d xs t p) : settled f p = 0 ↔ p = .out .buyer := by
  have b : Base f := h.1.1.elim (fun x => x.1) (fun x => x.1)
  have u := Nat.ne_of_gt b.2.2.1
  cases p with
  | held => simp [settled,Phase.restored,u]
  | out k => cases k <;> simp [settled,Phase.restored,u]

def demand : Phase → Bool | .held => true | _ => false

theorem can_ask (f : File) (d : Contribution) (xs : Tape) (t : Moment) :
    (∃ p, check f d xs t = some p ∧ demand p = true) ↔
     Effective f d t ∧ Valid f d (part xs t) ∧ payments (part xs t) = [] := by
  have eq (p : Phase) : demand p = true ↔ p = .held := by cases p <;> simp [demand]
  simp [eq,check_iff,Accounted,Report]

theorem frozen (f : File) (d : Contribution) (xs ys : Tape) (t : Moment)
    (h : part xs t = part ys t) : check f d xs t = check f d ys t := by simp [check,h]

end Dogma.Deposit
