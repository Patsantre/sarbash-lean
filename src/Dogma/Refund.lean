import Dogma.CessionWarrantyCases
import Dogma.Quotation
set_option autoImplicit false
namespace Dogma.Cession.Return


inductive Test where | list | together
  deriving DecidableEq, Repr
def applies (v : Test) (one two : Bool) : Bool :=
  match v with | .list => one || two | .together => one && two

theorem different (one two : Bool) :
    applies .list one two ≠ applies .together one two ↔ one ≠ two := by
  cases one <;> cases two <;> decide

inductive Allocation where | entire | value (n : Nat) | equalUnit | unpriced
  deriving DecidableEq, Repr

def refund (a : Allocation) (paid whole lost : Nat) : Option Nat :=
  if 0 < whole ∧ lost ≤ whole then
    match a with
    | .entire => some paid
    | .value n => if lost=whole then some paid else if lost=0 then some 0
      else if n ≤ paid then some n else none
    | .equalUnit => (Scale.mk lost whole).exact paid
    | .unpriced => if lost=whole then some paid else if lost=0 then some 0 else none
  else none

def Value (p w l n : Nat) : Allocation → Prop
  | .entire => n=p
  | .value x => if l=w then n=p else if l=0 then n=0 else n=x ∧ n ≤ p
  | .equalUnit => n*w = p*l
  | .unpriced => if l=w then n=p else if l=0 then n=0 else False

theorem valuation (a : Allocation) (p w l n : Nat) :
    refund a p w l = some n ↔ 0 < w ∧ l ≤ w ∧ Value p w l n a := by
  unfold refund
  split
  · next h =>
    cases a with
    | entire => simp [h,Value,eq_comm]
    | value k =>
      by_cases all : l=w
      · simp [Value,h,all,eq_comm]
      by_cases zero : l=0
      · simp [Value,h,all,zero,Nat.ne_of_gt h.1,eq_comm]
      simp [Value,h,all,zero]
      omega
    | equalUnit => simp [Scale.exact_iff,h,Value]
    | unpriced =>
      by_cases all : l=w
      · simp [Value,h,all,eq_comm]
      by_cases zero : l=0 <;> simp [Value,h,all,zero,Nat.ne_of_gt h.1,eq_comm]
  · next h => simp;omega

theorem upper (a : Allocation) (p w l n : Nat) (h : refund a p w l = some n) : n ≤ p := by
  obtain ⟨hw,hl,hv⟩ := (valuation a p w l n).mp h
  cases a with
  | equalUnit =>
    have g := Nat.mul_le_mul_left p hl
    change n*w=p*l at hv
    by_cases e : n ≤ p
    · exact e
    · have i := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge e) hw
      omega
  | _ => by_cases all : l=w <;> by_cases zero : l=0 <;> simp [Value,all,zero,Nat.ne_of_lt hw] at hv <;> omega

theorem allLost (p w : Nat) (h : 0 < w) : refund .equalUnit p w w = refund .entire p w w := by
  have a := (valuation .equalUnit p w w p).mpr ⟨h,Nat.le_refl _,rfl⟩
  have b := (valuation .entire p w w p).mpr ⟨h,Nat.le_refl _,rfl⟩
  rw [a,b]

theorem wholePrice (a p w) (pos : 0<w) : refund a p w w=some p := by
  rw [valuation]
  cases a <;> simp [Value,pos]

theorem onlyPart (p w l k n) (h : refund (.value k) p w l=some n)
    (partialOnly : n≠p) (positive : n≠0) : 0<l ∧ l<w ∧ n=k := by
  obtain ⟨_,le,v⟩ := (valuation ..).mp h
  simp only [Value] at v
  split at v
  · contradiction
  split at v
  · contradiction
  exact ⟨by omega,by omega,v.1⟩

structure Cost where
  id : Key
  about : Key
  cause : Warranty.Concern
  incurred : Nat
  known : Nat
  expense : Nat
  anyway : Nat
  included : Nat
  assignment : Move
  deriving DecidableEq, Repr

def eligible (m : Move) (why : List Warranty.Concern) (cut seen : Nat) (x : Cost) : Bool :=
  x.assignment == m && x.about == m.key && decide (x.cause ∈ why) && x.incurred ≤ cut && x.known ≤ seen

def valid (m : Move) (x : Cost) : Bool :=
  m.date.day ≤ x.incurred && x.incurred ≤ x.known && x.included ≤ x.expense-x.anyway

def net (x : Cost) := x.expense-x.anyway-x.included

def sum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => f x + sum f xs

theorem additions (m : Move) (xs : List Cost) (h : xs.all (valid m) = true) :
    sum net xs + sum Cost.included xs = sum (fun x => x.expense-x.anyway) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have a := h.1
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at a
    specialize ih h.2
    simp only [sum,net] at *
    omega

def calculate (m : Move) (xs : List Cost) (base : Nat) : Option (Nat × Nat) :=
  if Many.distinct (xs.map Cost.id) && xs.all (valid m) && sum Cost.included xs ≤ base
  then some (base,sum net xs) else none

theorem no_overlap (m : Move) (xs : List Cost) (p r d : Nat) :
    calculate m xs p = some (r,d) ↔
      Many.Distinct (xs.map Cost.id) ∧
      (∀ x ∈ xs, m.date.day ≤ x.incurred ∧ x.incurred ≤ x.known ∧ x.included ≤ x.expense-x.anyway) ∧
      sum Cost.included xs ≤ p ∧ r=p ∧ d + sum Cost.included xs =
        sum (fun x => x.expense-x.anyway) xs := by
  have one : xs.all (valid m) = true ↔
      (∀ x ∈ xs, m.date.day ≤ x.incurred ∧ x.incurred ≤ x.known ∧ x.included ≤ x.expense-x.anyway) := by
    simp [List.all_eq_true,valid,Bool.and_eq_true,and_assoc]
  rw [← one,← Many.distinct_iff]
  unfold calculate
  split
  · next h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [← additions m xs h.1.2]
    simp [h]
    omega
  · next h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    constructor
    · simp
    · rintro ⟨a,b,c,_⟩; exact (h ⟨⟨a,b⟩,c⟩).elim

def conclude (m : Move) (why : List Warranty.Concern) (cut seen base : Nat) (xs : List Cost) :=
  calculate m (xs.filter (eligible m why cut seen)) base

theorem qualified (m : Move) (why : List Warranty.Concern) (cut seen : Nat) (xs : List Cost) (x : Cost) :
    x ∈ xs.filter (eligible m why cut seen) ↔ x ∈ xs ∧ x.assignment=m ∧ x.about = m.key ∧
    x.cause ∈ why ∧ x.incurred ≤ cut ∧ x.known ≤ seen := by
  simp [List.mem_filter,eligible,Bool.and_eq_true,and_assoc]


inductive Result where | outside | assess | due (back damage : Nat)
  deriving Repr, DecidableEq

theorem oneBuyer (x : Cost) (m n : Move) (a b t u r s)
    (h : eligible m a t u x=true) (j : eligible n b r s x=true) : m=n := by
  have linked (g : Move) (w d z) (e : eligible g w d z x=true) : x.assignment=g := by
    simp [eligible,Bool.and_eq_true] at e
    exact e.1.1.1.1
  exact (linked m a t u h).symm.trans (linked n b r s j)



structure Risk where
  assignment : Move
  priceLoss : Warranty.Concern
  accepted : List Key
  allowed : Bool
  known : Bool
  deriving DecidableEq, Repr

def sinceBreach (m : Move) (policy : Risk) (findings : List Warranty.Finding) (seen : Nat) (x : Cost) :=
  decide (x.cause ∈ Warranty.defects m findings x.incurred seen policy.accepted policy.allowed)

private def priceIf (m : Move) (policy : Risk) (v : Test) (a : Allocation) (paid whole lost cut seen : Nat)
    (findings : List Warranty.Finding) (xs : List Cost) : Result :=
  let why := Warranty.defects m findings cut seen policy.accepted policy.allowed
  let one := why.any (fun x => match x with | .foundational _ => true | _ => false)
  let two := why.any (fun x => match x with | .foundational _ => false | _ => true)
  if cut < m.date.day ∨ seen < cut then .assess else
  if !applies v one two then .outside else
  if !(xs.filter (eligible m why cut seen)).all (sinceBreach m policy findings seen) then .assess else
    match (refund a paid whole lost).bind (fun q => conclude m why cut seen q xs) with
    | none => .assess
    | some z => .due z.1 z.2


def entitled (v : Test) (why : List Warranty.Concern) :=
  applies v (why.any (fun x => match x with | .foundational _ => true | _ => false))
    (why.any (fun x => match x with | .foundational _ => false | _ => true))

private theorem priceIf_iff (m : Move) (policy : Risk) (v : Test) (a : Allocation) (p w l t s : Nat)
    (fs : List Warranty.Finding) (xs : List Cost) (r d : Nat) :
    let why := Warranty.defects m fs t s policy.accepted policy.allowed
    let ys := xs.filter (eligible m why t s)
    priceIf m policy v a p w l t s fs xs = .due r d ↔
      m.date.day ≤ t ∧ t ≤ s ∧ entitled v why=true ∧
      (∀ x ∈ ys, x.cause ∈ Warranty.defects m fs x.incurred s policy.accepted policy.allowed) ∧
      (0 < w ∧ l ≤ w ∧ Value p w l r a) ∧
      Many.Distinct (ys.map Cost.id) ∧
      (∀ x ∈ ys, m.date.day ≤ x.incurred ∧ x.incurred ≤ x.known ∧ x.included ≤ x.expense-x.anyway) ∧
      sum Cost.included ys ≤ r ∧ d+sum Cost.included ys = sum (fun x => x.expense-x.anyway) ys := by
  intro why ys
  have conditional (y : Option (Nat × Nat)) :
      (match y with | none => Result.assess | some z => Result.due z.1 z.2) = .due r d ↔ y = some (r,d) := by
    cases y with
    | none => simp
    | some z => cases z; simp
  have step : (refund a p w l).bind (fun q => calculate m ys q) = some (r,d) ↔
      (0 < w ∧ l ≤ w ∧ Value p w l r a) ∧
      Many.Distinct (ys.map Cost.id) ∧
      (∀ x ∈ ys, m.date.day ≤ x.incurred ∧ x.incurred ≤ x.known ∧ x.included ≤ x.expense-x.anyway) ∧
      sum Cost.included ys ≤ r ∧ d+sum Cost.included ys = sum (fun x => x.expense-x.anyway) ys := by
    simp only [Option.bind_eq_some,valuation,no_overlap]
    constructor
    · rintro ⟨q,e,g,h,k,rfl,j⟩
      exact ⟨e,g,h,k,j⟩
    · rintro ⟨e,g,h,k,j⟩
      exact ⟨r,e,g,h,k,rfl,j⟩
  change (if t < m.date.day ∨ s < t then Result.assess else
    if !entitled v why then .outside else if !ys.all (sinceBreach m policy fs s) then .assess else
      match (refund a p w l).bind (fun q => calculate m ys q) with
      | none => .assess | some z => .due z.1 z.2) = .due r d ↔ _
  have check : ys.all (sinceBreach m policy fs s) = true ↔
      (∀ x ∈ ys, x.cause ∈ Warranty.defects m fs x.incurred s policy.accepted policy.allowed) := by
    simp [List.all_eq_true,sinceBreach]
  rw [← check,← step,← conditional]
  by_cases h : t < m.date.day ∨ s < t
  · rw [if_pos h]
    simp; omega
  · have u : m.date.day ≤ t := by omega
    have j : t ≤ s := by omega
    rw [if_neg h]
    cases entitled v why <;> cases ys.all (sinceBreach m policy fs s) <;> simp [u,j]


def basis (m : Move) (policy : Risk) (cut seen : Nat) (fs : List Warranty.Finding) :=
  Warranty.defects m fs cut seen policy.accepted policy.allowed

def claim (m : Move) (policy : Risk) (v : Test) (a : Allocation) (paid whole lost cut seen : Nat)
    (findings : List Warranty.Finding) (xs : List Cost) : Result :=
  if policy.assignment=m ∧ policy.known=true ∧ Many.distinct (xs.map Cost.id)=true then
    let reasons := basis m policy cut seen findings
    if entitled v reasons && !decide (policy.priceLoss ∈ reasons) then .assess
    else priceIf m policy v a paid whole lost cut seen findings xs
  else .assess

theorem due_iff (m : Move) (policy : Risk) (v : Test) (a : Allocation) (p w l t s : Nat)
    (fs : List Warranty.Finding) (xs : List Cost) (r d : Nat) :
    let why := basis m policy t s fs
    let ys := xs.filter (eligible m why t s)
    claim m policy v a p w l t s fs xs = .due r d ↔
      policy.assignment=m ∧ policy.known=true ∧ Many.Distinct (xs.map Cost.id) ∧
      policy.priceLoss ∈ why ∧
      m.date.day ≤ t ∧ t ≤ s ∧ entitled v why=true ∧
      (∀ x ∈ ys, x.cause ∈ basis m policy x.incurred s fs) ∧
      (0 < w ∧ l ≤ w ∧ Value p w l r a) ∧
      Many.Distinct (ys.map Cost.id) ∧
      (∀ x ∈ ys, m.date.day ≤ x.incurred ∧ x.incurred ≤ x.known ∧ x.included ≤ x.expense-x.anyway) ∧
      sum Cost.included ys ≤ r ∧ d+sum Cost.included ys = sum (fun x => x.expense-x.anyway) ys := by
  intro why ys
  rw [← Many.distinct_iff]
  change (if policy.assignment=m ∧ policy.known=true ∧ Many.distinct (xs.map Cost.id)=true
    then (if entitled v why && !decide (policy.priceLoss ∈ why) then Result.assess
      else priceIf m policy v a p w l t s fs xs)
    else Result.assess) = .due r d ↔ _
  by_cases good : policy.assignment=m ∧ policy.known=true ∧ Many.distinct (xs.map Cost.id)=true
  · rw [if_pos good,and_iff_right good.1,and_iff_right good.2.1,and_iff_right good.2.2]
    by_cases e : policy.priceLoss ∈ why
    · rw [and_iff_right e]
      simp only [decide_eq_true e,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false,true_and]
      exact priceIf_iff ..
    · rw [decide_eq_false e]
      simp only [e,false_and,iff_false]
      simp only [decide_eq_false e,Bool.not_false,Bool.and_true,false_and,iff_false]
      split
      · simp
      · intro h
        have k := (priceIf_iff ..).mp h
        exact (by assumption : ¬ entitled v why=true) k.2.2.1
  · rw [if_neg good]
    constructor
    · intro h; cases h
    · exact fun q => (good ⟨q.1,q.2.1,q.2.2.1⟩).elim

theorem fullReturn (m policy v a p w t s fs xs r d)
    (h : claim m policy v a p w w t s fs xs=.due r d) : r=p := by
  have v := ((due_iff ..).mp h).2.2.2.2.2.2.2.2.1
  have q := (valuation ..).mpr v
  rw [wholePrice _ _ _ v.1] at q
  exact (Option.some.inj q).symm

theorem noAccepted (m policy v a p w l t s fs xs r d id)
    (h : claim m policy v a p w l t s fs xs=.due r d)
    (price : policy.priceLoss=.objection id) (ok : policy.allowed=true) :
    id ∉ policy.accepted := by
  have key := ((due_iff ..).mp h).2.2.2.1
  rw [price] at key
  obtain ⟨_,_,_,_,k⟩ := (Warranty.appears ..).mp key
  exact fun i => Bool.noConfusion (((Warranty.onlyAccepted ..).mpr ⟨ok,i⟩).symm.trans k)
end Dogma.Cession.Return
