import Dogma.ReturnApplication
import Dogma.Reaction





set_option autoImplicit false
namespace Dogma.Deposit.Returned.Reciprocity
open Exchange

structure Input where
  f : File
  d : Contribution
  tape : Tape
  cut : Moment
  exchange : Exchange.Case
  choice : Choice
  letter : Application.Letter
  basis : ReturnLink
  evident : Bool
  recordsComplete : Bool

def scope (x : Input) :=
  x.recordsComplete && release x.f == Release.simple && price x.f.debt.object &&
  x.exchange.p.second == x.f.debt && x.exchange.p.first.source == x.f.debt.source &&
  x.exchange.xs == [x.d.receipt] && x.f.date.earlier x.choice.declaration.time &&
  EventKeys.distinct (x.choice.declaration.uid :: movements x.d (part x.tape x.cut)) &&
  (part x.tape x.cut).all (fun e => e.time != x.choice.declaration.time)

def Scope (x : Input) :=
  x.recordsComplete = true ∧ release x.f = .simple ∧ (∃ c, x.f.debt.object = .money c) ∧
  x.exchange.p.second = x.f.debt ∧ x.exchange.p.first.source = x.f.debt.source ∧
  x.exchange.xs = [x.d.receipt] ∧ x.f.date.earlier x.choice.declaration.time = true ∧
  EventKeys.Unique (x.choice.declaration.uid :: movements x.d (part x.tape x.cut)) ∧
  ∀ e ∈ part x.tape x.cut, e.time ≠ x.choice.declaration.time

theorem scope_iff (x) : scope x = true ↔ Scope x := by
  have p : price x.f.debt.object = true ↔ ∃ c, x.f.debt.object = .money c := by
    cases x.f.debt.object <;> simp [price]
  simp only [scope,Scope,Bool.and_eq_true,p,beq_iff_eq,bne_iff_ne,EventKeys.distinct_iff,
    List.all_eq_true,and_assoc]

def audit (x : Input) :=
  let xs := part x.tape x.cut
  x.letter.thisRequest && x.basis.sameBasis && x.basis.refusal == x.choice.declaration.uid &&
  xs.any (fun e => e.uid == x.letter.posted && e.what.move == .sent &&
    x.choice.declaration.time.earlier e.time &&
    xs.any fun r => r.uid == x.letter.arrived && r.what.move == .request x.letter.posted &&
      e.time.earlier r.time &&
      (payments xs).any fun a => a.uid == x.basis.withdrawal && r.time.earlier a.time &&
        a.what.move == .paid .buyer x.f.debt.object x.f.debt.units) &&
    xs.all fun r => !(r.what.move == .request x.letter.posted) || r.uid == x.letter.arrived

def Attributed (x : Input) :=
  let xs := part x.tape x.cut
  x.letter.thisRequest = true ∧ x.basis.sameBasis = true ∧
  x.basis.refusal = x.choice.declaration.uid ∧
  (∃ e ∈ xs, e.uid = x.letter.posted ∧ e.what.move = .sent ∧
     x.choice.declaration.time.earlier e.time = true ∧
     ∃ r ∈ xs, r.uid = x.letter.arrived ∧ r.what.move = .request x.letter.posted ∧
       e.time.earlier r.time = true ∧ ∃ a ∈ payments xs, a.uid = x.basis.withdrawal ∧
        r.time.earlier a.time = true ∧ a.what.move = .paid .buyer x.f.debt.object x.f.debt.units) ∧
  ∀ r ∈ xs, r.what.move = .request x.letter.posted → r.uid = x.letter.arrived

theorem audit_iff (x) : audit x = true ↔ Attributed x := by
  have impl (a b : Prop) : (¬ a ∨ b) ↔ (a → b) :=
    ⟨fun j z => j.resolve_left (fun w => w z),fun g => (Classical.em a).elim
      (fun y => Or.inr (g y)) Or.inl⟩
  simp [audit,Attributed,List.any_eq_true,List.all_eq_true,and_assoc,impl]

def returned (x : Input) : Option Balance := do
  if !(scope x && effective x.exchange x.choice x.cut x.evident) then none else
  let phase ← check x.f x.d x.tape x.cut
  let ends := change x.exchange (some x.choice) x.cut x.evident == .dissolved
  pure (after x.f phase ends false false false none)

def linked (x : Input) :=
  returned x == some ⟨.left,0,false⟩ && audit x

def Left (x : Input) :=
  Scope x ∧ Accounted x.f x.d x.tape x.cut (.out .buyer) ∧
  x.choice.action = .abandon ∧ effective x.exchange x.choice x.cut x.evident = true

theorem out_iff (x) :
    returned x = some ⟨.left,0,false⟩ ↔ Left x := by
  have e : change x.exchange (some x.choice) x.cut x.evident = .dissolved ↔
      x.choice.action = .abandon ∧ effective x.exchange x.choice x.cut x.evident = true := by
    simp [dissolved_iff]
  simp only [returned,Left,← scope_iff,← check_iff,← e]
  by_cases k : effective x.exchange x.choice x.cut x.evident = true
  case neg =>
    have no : change x.exchange (some x.choice) x.cut x.evident ≠ .dissolved := fun g => k (e.mp g).2
    simp [k,no]
  rw [k,Bool.and_true]
  cases scope x <;> simp
  cases check x.f x.d x.tape x.cut with
  | none => simp
  | some p =>
    cases p with
    | held => simp [after,Phase.restored]
    | out k => cases k <;> simp [after,Phase.restored]

theorem linked_iff (x) : linked x = true ↔ Left x ∧ Attributed x := by
  simp only [linked,Bool.and_eq_true,beq_iff_eq,out_iff,audit_iff]

theorem result {x} (h : linked x = true) :
    settled x.f (.out .buyer) = 0 ∧ x.choice.declaration.what.who = x.f.debt.debtor ∧
    x.choice.declaration.what.toWhom = x.f.debt.creditor ∧
    x.choice.declaration.what.debt = x.f.debt.key ∧
    Received x.exchange.p.first x.choice.declaration.time x.exchange.xs 0 ∧
    (x.exchange.due.earlier x.choice.declaration.time = true ∨ x.evident = true) ∧
    change x.exchange (some x.choice) x.cut x.evident = .dissolved ∧
    returned x = some ⟨.left,0,false⟩ := by
  obtain ⟨s,b,a,k⟩ := ((linked_iff ..).mp h).1
  obtain ⟨_,d,u,v,_,_,_,_,_,_,_,_,_,m,n⟩ := (effective_iff ..).mp k
  rw [s.2.2.2.1] at u v d
  exact ⟨(reversed_iff _ _ _ _ _ b).mpr rfl,u,v,d,m,n,(dissolved_iff ..).mpr ⟨_,rfl,a,k⟩,
    (out_iff ..).mpr ((linked_iff ..).mp h).1⟩

end Dogma.Deposit.Returned.Reciprocity
