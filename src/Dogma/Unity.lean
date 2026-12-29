import Dogma.CessionTrials



set_option autoImplicit false
namespace Dogma.Unity

inductive Fate where | separate | gone | retained
  deriving DecidableEq, Repr

def rule (b : Bond) (law nature : Bool) : Fate :=
  if b.debtor != b.creditor then .separate else
  if law || nature then .retained else .gone

theorem separate (b : Bond) (l n : Bool) :
    rule b l n = .separate ↔ b.debtor ≠ b.creditor := by
  by_cases h : b.debtor=b.creditor <;> cases l <;> cases n <;> simp [rule,h]

theorem normal (b : Bond) (l n : Bool) :
    rule b l n = .gone ↔ b.debtor=b.creditor ∧ l=false ∧ n=false := by
  by_cases h : b.debtor=b.creditor <;> cases l <;> cases n <;> simp [rule,h]

theorem exception (b : Bond) (l n : Bool) :
    rule b l n = .retained ↔ b.debtor=b.creditor ∧ (l=true ∨ n=true) := by
  by_cases h : b.debtor=b.creditor <;> cases l <;> cases n <;> simp [rule,h]


def possibilities (b : Bond) (law nature : Evidence) :=
  law.options.bind fun l => nature.options.map fun n => rule b l n

theorem possible (b : Bond) (l n : Evidence) (s : Fate) :
    s ∈ possibilities b l n ↔ ∃ x y, l.allows x=true ∧ n.allows y=true ∧ rule b x y=s := by
  simp only [possibilities,Joint.collect,List.mem_map,Evidence.option_iff]
  constructor
  · rintro ⟨x,u,y,v,g⟩; exact ⟨x,y,u,v,g⟩
  · rintro ⟨x,y,u,v,g⟩; exact ⟨x,u,y,v,g⟩

def outcome (b : Bond) (l n : Evidence) :=
  Evidence.conclude (possibilities b l n) (· == .gone)

theorem outcome_iff (b : Bond) (l n : Evidence) :
    outcome b l n = .yes ↔ b.debtor=b.creditor ∧ l=.no ∧ n=.no := by
  by_cases h : b.debtor=b.creditor <;> cases l <;> cases n <;>
    simp [outcome,possibilities,Evidence.options,Evidence.allows,Evidence.conclude,
      List.bind,List.filter,rule,h] <;> decide



open Cession

def eligible : Basis → Bool
  | .agreement _ | .inheritance .. | .reorganization .. => true
  | _ => false

def own (r : Right) (e : Event) (t : Moment) (allowed : Bool) :=
  let m := e.move
  m.deal == r.b.deal && m.key == r.b.key && m.old == r.b.creditor &&
  m.debtor == r.b.debtor && m.old != m.debtor && m.next == m.debtor &&
  r.char == .ordinary && eligible e.cause && dueTo r m e.cause &&
  decide (0 < count r e.cause) && allowed && m.date.through t && certain e t

def ToDebtor (r : Right) (e : Event) (t : Moment) (allowed : Bool) :=
  e.move.deal=r.b.deal ∧ e.move.key=r.b.key ∧ e.move.old=r.b.creditor ∧
  e.move.debtor=r.b.debtor ∧ e.move.old≠e.move.debtor ∧ e.move.next=e.move.debtor ∧
  r.char=.ordinary ∧ eligible e.cause=true ∧ Trigger r e.move e.cause ∧ 0<count r e.cause ∧
  allowed=true ∧ e.move.date.through t=true ∧
  ∃ d, e.known=some d ∧ e.move.date.through d=true ∧ d.through t=true

theorem own_iff (r e t a) : own r e t a=true ↔ ToDebtor r e t a := by
  cases k : e.known <;> simp [own,ToDebtor,trigger_iff,certain,k,Option.any,and_assoc]

def toSelf (r : Right) (e : Event) (t : Moment) (a l n : Bool) :=
  if own r e t a then
    let s := Cession.splitAt r e.move (count r e.cause)
    some (s,rule s.acquired.b l n)
  else none

theorem transmission (r e t a l n s f) :
    toSelf r e t a l n = some (s,f) ↔
    ToDebtor r e t a ∧ Split r e.move (count r e.cause) s ∧
      (f=if l || n then Fate.retained else Fate.gone) := by
  rw [←own_iff,←split_iff]
  by_cases h : own r e t a=true
  · have u : e.move.next=r.b.debtor := by
      have v := ((own_iff ..).mp h).2.2.2
      exact v.2.2.1.trans v.1
    simp only [toSelf,h,if_true,Option.some.injEq,Prod.mk.injEq,true_and]
    simp [rule,Cession.splitAt,u]
    exact fun _ => eq_comm
  · simp [toSelf,h]

theorem new_scope (r e t a) (h : ToDebtor r e t a) :
    change r e t a = none := by
  have q : ¬Matches r e.move := fun p => p.2.2.2.2.2.1 h.2.2.2.2.2.1.symm
  cases u : change r e t a with
  | none => rfl
  | some s => exact False.elim (q ((change_iff ..).mp u).2.2.1)

theorem shares (r e t a l n s) (h : toSelf r e t a l n = some (s,.gone)) :
    0<s.acquired.b.units ∧ s.acquired.b.units+s.prior.b.units = r.b.units ∧
    s.prior.b.creditor=r.b.creditor ∧ s.acquired.b.creditor=r.b.debtor := by
  obtain ⟨v,w,_⟩ := (transmission ..).mp h
  have c := (remains _ _ _ _ w (ceiling _ _)).1
  have k := v.2.2.2
  exact ⟨by rw [w.2.1];exact v.2.2.2.2.2.2.2.2.2.1,c,
    by rw [w.1],by rw [w.2.1];exact k.2.2.1.trans k.1⟩
end Dogma.Unity
