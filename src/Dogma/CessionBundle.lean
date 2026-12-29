import Dogma.CessionPartialPublic
import Dogma.Election
set_option autoImplicit false
namespace Dogma.Cession.Bundle




inductive Link where
  | creditInterest | lateInterest | penalty | guaranty | collateral | other (id : Key)
  deriving Repr, DecidableEq
inductive Reading where | together | enumerate
  deriving Repr, DecidableEq
inductive Rule where | retain | convey
  deriving Repr, DecidableEq
structure Term where
  key : Key
  law : Option Rule := none
  contract : Option Rule := none
  valid : Bool := true
  named : Bool := false
  deriving Repr, DecidableEq

def take (v : Reading) (f : Term) :=
  match f.law with
  | some q => q == Rule.convey
  | none => match if f.valid then f.contract else none with
    | some q => q == Rule.convey
    | none => v == Reading.together || f.named

def Default (v : Reading) (f : Term) :=
  f.law = some .convey ∨ f.law = none ∧
   ((f.valid = true ∧ f.contract = some .convey) ∨
    (f.valid = false ∨ f.contract = none) ∧ (v = .together ∨ f.named = true))

theorem take_iff (v : Reading) (f : Term) : take v f = true ↔ Default v f := by
  cases h : f.law with
  | some z => simp [take,Default,h]
  | none =>
    cases y : f.valid <;> cases c : f.contract <;> simp [take,Default,h,y,c]

structure Satellite where
  term : Term
  deal : Deal
  primaryKey : Key
  holder : Person
  kind : Link
  since : Moment
  ended : Option Moment := none
  linked : Bool := true
  amount : Option Nat := none
  deriving Repr, DecidableEq

def present (m : Move) (a : Satellite) :=
  a.deal == m.deal && a.primaryKey == m.key && a.holder == m.old &&
    a.since.through m.date && !(a.ended.any (·.through m.date)) && a.linked

def Attached (m : Move) (a : Satellite) :=
  a.deal = m.deal ∧ a.primaryKey = m.key ∧ a.holder = m.old ∧
    a.since.through m.date = true ∧
    (∀ t, a.ended = some t → t.through m.date = false) ∧ a.linked = true

theorem present_iff (m : Move) (a : Satellite) :
    present m a = true ↔ Attached m a := by
  cases h : a.ended <;> simp [present,Attached,h,Option.any,and_assoc]

def attached (v : Reading) (m : Move) (xs : List Satellite) :=
  (xs.filter (fun a => present m a && take v a.term)).map (fun a => {a with holder:=m.next})

theorem follows (v : Reading) (m : Move) (xs : List Satellite) (y : Satellite) :
    y ∈ attached v m xs ↔ ∃ a ∈ xs, Attached m a ∧ Default v a.term ∧ {a with holder:=m.next}=y := by
  simp [attached,List.mem_map,List.mem_filter,present_iff,take_iff,and_assoc]




def secures (w : Link) := w == Link.guaranty || w == Link.collateral
def earns (w : Link) := w == Link.creditInterest || w == Link.lateInterest

def pointer (kind : Link → Bool) (ys : List Satellite) (old : Option Key) :=
  old.bind fun k =>
    if ys.any (fun a => a.term.key == k && kind a.kind) then some k else none

theorem pointer_iff (kind ys old k) :
    pointer kind ys old=some k ↔ old=some k ∧
      ∃ a ∈ ys, a.term.key=k ∧ kind a.kind=true := by
  cases old with
  | none => simp [pointer]
  | some i =>
    simp only [pointer,Option.bind,Option.some.injEq]
    by_cases z : i=k
    · subst i
      simp [List.any_eq_true]
    · split <;> simp [z]

def linkedRight (r : Right) (ys : List Satellite) : Right :=
  {r with terms:={r.terms with
    security:=pointer secures ys r.terms.security
    interestTerms:=pointer earns ys r.terms.interestTerms}}

def takeAll (r : Right) (e : Event) (t : Moment) (p : Bool) (v : Reading) (xs : List Satellite) :=
  (change r e t p).bind (fun s =>
    if s.prior.b.units = 0 ∧ Many.distinct (r.b.key :: xs.map (·.term.key)) = true
    then
      let ys := attached v e.move xs
      some (linkedRight s.acquired ys,ys) else none)

theorem whole_iff (r : Right) (e : Event) (t : Moment) (p : Bool) (v : Reading)
    (xs : List Satellite) (b : Right) (ys : List Satellite) :
    takeAll r e t p v xs = some (b,ys) ↔
    ∃ s, Change r e t p s ∧ s.prior.b.units = 0 ∧ Many.Distinct (r.b.key :: xs.map (·.term.key)) ∧
       linkedRight s.acquired (attached v e.move xs) = b ∧ attached v e.move xs = ys := by
  simp only [takeAll,Option.bind_eq_some,change_iff]
  apply exists_congr; intro s
  rw [←Many.distinct_iff]
  by_cases u : s.prior.b.units = 0 ∧ Many.distinct (r.b.key :: xs.map (·.term.key)) = true
  · simp [u.1,u.2]
  · rw [if_neg u];simp [←and_assoc]
    intro _ a h
    exact False.elim (u ⟨a,h⟩)

theorem separateKey (r e t p v xs b ys) (h : takeAll r e t p v xs=some (b,ys))
    (y : Satellite) (mem : y ∈ ys) : y.term.key≠r.b.key := by
  obtain ⟨s,_,_,d,_,rfl⟩ := (whole_iff ..).mp h
  obtain ⟨a,g,_,_,rfl⟩ := (follows ..).mp mem
  cases d with
  | cons notIn _ =>
    intro eq
    exact notIn (List.mem_map.mpr ⟨a,g,eq⟩)

theorem references (r e t p v xs b ys) (h : takeAll r e t p v xs=some (b,ys)) (k : Key) :
    b.terms.due=r.terms.due ∧
    (b.terms.security=some k ↔ r.terms.security=some k ∧
      ∃ a ∈ ys, a.term.key=k ∧ secures a.kind=true) ∧
    (b.terms.interestTerms=some k ↔ r.terms.interestTerms=some k ∧
      ∃ a ∈ ys, a.term.key=k ∧ earns a.kind=true) := by
  obtain ⟨s,d,_,_,rfl,rfl⟩ := (whole_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,w⟩ := d
  rw [w.1]
  exact ⟨rfl,pointer_iff ..,pointer_iff ..⟩



def checked (complete : Bool) (r : Right) (e : Event) (t : Moment) (p : Bool)
    (v : Reading) (xs : List Satellite) :=
  let stock := xs.filter (present e.move)
  if complete && linkedRight r stock == r then takeAll r e t p v xs else none

theorem checked_iff (complete r e t p v xs b ys) :
    checked complete r e t p v xs=some (b,ys) ↔ complete=true ∧
    linkedRight r (xs.filter (present e.move))=r ∧ takeAll r e t p v xs=some (b,ys) := by
  simp only [checked,Bool.and_eq_true,beq_iff_eq]
  split <;> simp_all

theorem binding (a : Alternative.Case) (v : Alternative.Reading) (p : Person)
    (ordinary : a.grantTo = none) (t : Moment) (h : t.through a.deadline = true) :
    Alternative.beforeChoice v {a with k:=p} t = a.d ∧
    Alternative.beforeChoice v a t = a.d := by
  simp [Alternative.beforeChoice,Alternative.holder,ordinary,h]

theorem delay (a : Alternative.Case) (v : Alternative.Reading) (p : Person)
    (ordinary : a.grantTo = none) (t : Moment) (h : t.through a.deadline = false) :
    Alternative.beforeChoice v {a with k:=p} t = p := by
  simp [Alternative.beforeChoice,Alternative.holder,Alternative.passes,ordinary,h]
end Dogma.Cession.Bundle
