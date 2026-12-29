import Dogma.ActiveExamples
import Dogma.EventKeys
import Dogma.ForeignTender
set_option autoImplicit false
namespace Dogma.Plural.Active.Forms
open Trials

def options (v : Priority) (f : FileAt) (ls : List Letter) (t : Moment) :=
  let xs := candidates v f 10 t ls
  let a := decide (20 ∈ xs)
  let b := decide (21 ∈ xs)
  [(free f 10 t ls).toNat,(!b).toNat,(!a).toNat,(a && b).toNat]

def event (id p d : Nat) := if d = 0 then [] else [paper id p d 1]
def first (mode a b : Nat) :=
  options (if mode == 1 then .first else .all) base (event 1 20 a ++ event 2 21 b) (day 10)

def stays (d : Nat) (a b x : Bool) :=
  let ext := (if a then [20] else []) ++ (if b then [21] else [])
  options .all (delay ext) ([paper 1 20 5 1,paper 2 21 10 1] ++
    if x then [paper 3 20 12 1] else []) (day d)

def later (k n : Nat) (sent : Bool) : Option (List Nat) := do
  let ls := if sent then [paper 1 21 8 2] else []
  let xs := [wire 2 20 40 7 3,wire 3 k n 10 5]
  let z ← evaluate .fixed .all base ⟨ls,xs⟩ (day 10)
  let ok ← effect .fixed k (target .all base 10 ⟨10,5⟩ ls)
  return [n-z.excess,z.due,z.due,z.excess,ok.toNat]

def obligation (f : File) (p q n : Nat) :=
  {f.route p q with basis:=Ground.derived f.key,units:=n}

def inside (f : File) (p q : Person) (xs : Table) (es : List Wire) (t u : Moment) := do
  if !(Foreign.money f.object && t.through u && Many.distinct (xs.map Prod.fst) && internal f .holders p q && Trace.ordered es && es.all (fun e => t.earlier e.time))
    then none else
  let n ← find xs q
  return settle n (volume (obligation f p q n) u es)

theorem inside_iff (f : File) (p q : Person) (xs : Table) (es : List Wire) (t u : Moment)
    (z : Account) :
    inside f p q xs es t u = some z ↔
      ((∃ k, f.object=.money k) ∧ t.through u = true ∧ Many.Distinct (xs.map Prod.fst) ∧ internal f .holders p q = true ∧ Trace.Admissible es ∧
        ∀ e ∈ es, t.earlier e.time = true) ∧
      ∃ n paid, find xs q = some n ∧ Received (obligation f p q n) u es paid ∧ Balances n paid z := by
  have rel : (Foreign.money f.object && t.through u && Many.distinct (xs.map Prod.fst) && internal f .holders p q && Trace.ordered es && es.all (fun e => t.earlier e.time)) = true ↔
      ((∃ k, f.object=.money k) ∧ t.through u = true ∧ Many.Distinct (xs.map Prod.fst) ∧ internal f .holders p q = true ∧ Trace.Admissible es ∧
        ∀ e ∈ es, t.earlier e.time = true) := by
    simp [Foreign.money_iff,Many.distinct_iff,Trace.ordered_iff,List.all_eq_true,and_assoc]
  simp only [inside,←rel,←received_iff,←settle_iff]
  cases (Foreign.money f.object && t.through u && Many.distinct (xs.map Prod.fst) && internal f .holders p q && Trace.ordered es && es.all (fun e => t.earlier e.time)) <;>
    simp [bind,Option.bind_eq_some]

theorem address (f : File) (p q k n m : Nat) (e : Wire)
    (a : (obligation f p q n).direct e = true) (b : (obligation f p k m).direct e = true) :
    q = k := by
  exact ((direct_iff ..).mp a).2.2.1.2.1.trans ((direct_iff ..).mp b).2.2.1.2.1.symm

def repays (a b : Nat) :=
  [wire 2 20 10 11 1 21] ++ (if a = 0 then [] else [wire 3 20 a 11 2 21]) ++
    if b = 0 then [] else [wire 4 22 b 11 3 21]

def fromReceipt (v : Method) (u : Effect) (p q : Person) (a : FileAt) (r : Tape)
    (t cut : Moment) (stakes : Table) (terms : Arrangement) (es : List Wire)
    (priority := Priority.all) := do
  if wholeThing a.debt then none else
  if !(EventKeys.disjoint r.handovers es && EventKeys.disjoint r.demands es) then none else
  let xs ← settlement v u p a r t stakes terms priority
  inside a.debt.file p q xs es t cut

theorem fromReceipt_iff (v : Method) (u : Effect) (p q : Person) (a : FileAt) (r : Tape)
    (t cut : Moment) (stakes : Table) (terms : Arrangement) (es : List Wire) (z : Account)
    (priority : Priority) :
    fromReceipt v u p q a r t cut stakes terms es priority = some z ↔
      wholeThing a.debt = false ∧
      (EventKeys.disjoint r.handovers es = true ∧ EventKeys.disjoint r.demands es = true) ∧
      ∃ xs, ((∃ k, a.debt.file.object = .money k) ∧ ∃ b, evaluate u priority a r t = some b ∧
        (p ∈ a.debt.file.group.holders.ids ∧ b.due = 0 ∧ ShareBack.byPerson p b.credits = a.debt.file.face) ∧
        ∃ base parts, directed a.debt.file v stakes terms = some base ∧ Agrees a.debt.file .holders base parts ∧
          ShareBack.others p parts = xs) ∧ inside a.debt.file p q xs es t cut = some z := by
  have d : wholeThing a.debt=false ∨ wholeThing a.debt=true := by cases wholeThing a.debt <;> simp
  rcases d with hd|hd
  case inr => simp [fromReceipt,hd]
  rw [and_iff_right hd]
  simp only [fromReceipt,hd,Bool.false_eq_true,if_false]
  rw [←Bool.and_eq_true]
  cases (EventKeys.disjoint r.handovers es && EventKeys.disjoint r.demands es) <;>
    simp [bind,settlement_iff,hd,Option.bind_eq_some,distribute_iff]

def portion (n q d : Nat) (es : List Wire) :=
  fromReceipt .agreedOnly .fixed 21 q (banks 100) ⟨[],[wire 1 21 n 10 1]⟩
    (day 10) (day d) [] (.written [(20,30),(21,50),(22,20)]) es

theorem receiptTime :
    portion 100 20 9 [] = none ∧ portion 100 20 10 [] = some ⟨0,30,0⟩ ∧
    portion 99 20 10 [] = none ∧ portion 100 20 11 [wire 1 20 10 11 1 21] = none ∧
    portion 100 20 11 [wire 2 20 10 11 1 21] = some ⟨10,20,0⟩ ∧
    portion 100 22 11 [wire 2 20 10 11 1 21] = some ⟨0,20,0⟩ ∧
    inside (banks 100).debt.file 21 20 [(20,30)] [] (day 10) (day 9) = none ∧
    inside (banks 100).debt.file 21 20 [(20,30),(20,29)] [] (day 10) (day 11) = none := by decide

def indivisibleCase (o : Object) (indiv : Bool) :=
  let f := {tractor with object:=o}
  let a := {base with debt:={debt with file:=f,holders:={agreed:=true,indivisible:=indiv}}}
  fromReceipt .agreedOnly .fixed 21 20 a ⟨[],[wire 1 21 100 10 1 10 o]⟩
    (day 10) (day 11) [] (.written [(20,50),(21,50)]) [wire 2 20 50 11 1 21 o]

theorem noHalfThing :
    indivisibleCase (.thing 7) true = none ∧ indivisibleCase (.thing 7) false = none ∧
    indivisibleCase (.money 1) true = none ∧
    indivisibleCase (.money 1) false = some ⟨50,0,0⟩ := by decide

def divide (a b : Nat) : Option (List Nat) := do
  let x ← portion 100 20 20 (repays a b)
  let y ← portion 100 22 20 (repays a b)
  return [x.openAmount,0,y.openAmount,x.openAmount+y.openAmount,x.extra+y.extra]

theorem checks :
    first 0 4 0 = [1,1,1,0] ∧ first 0 5 10 = [0,0,0,1] ∧
    first 1 5 10 = [0,1,0,0] ∧ first 1 10 10 = [0,0,0,1] ∧
    stays 11 true true true = [1,1,1,0] ∧ stays 12 true true false = [1,1,1,0] ∧
    stays 12 true true true = [0,1,0,0] ∧
    later 20 70 false = some [60,0,0,10,1] ∧ later 20 70 true = some [0,60,60,70,0] ∧
    divide 25 0 = some [0,0,20,20,5] ∧ divide 19 21 = some [1,0,0,1,1] ∧
    divide 20 20 = some [0,0,0,0,0] := by decide

end Dogma.Plural.Active.Forms
