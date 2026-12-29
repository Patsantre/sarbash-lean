import Dogma.CessionLatest
import Dogma.CessionPossible
set_option autoImplicit false
namespace Dogma.Cession.Mail




inductive Action where
  | pass (m : Move) (reason : Basis) (allowed : Bool)
  | pay (d : Delivery)
  deriving Repr, DecidableEq

structure State where
  first : Person
  current : Right
  history : List Move := []
  toHolder : Nat := 0
  toOthers : Nat := 0
  ineffective : Nat := 0
  deriving Repr, DecidableEq

def beginAt (r : Right) : State := {first:=r.b.creditor,current:=r}

def transfer (s : State) (m : Move) (c : Basis) (ok : Bool) : Option State := do
  let a ← change s.current ⟨m,c,some m.date⟩ m.date ok
  if a.prior.b.units = 0 then some {s with current:=a.acquired,history:=s.history ++ [m]} else none

theorem step_iff (s : State) (m : Move) (c : Basis) (ok : Bool) (u : State) :
    transfer s m c ok = some u ↔
    ∃ a, Change s.current ⟨m,c,some m.date⟩ m.date ok a ∧ a.prior.b.units = 0 ∧
      {s with current:=a.acquired,history:=s.history ++ [m]}=u := by
  simp only [transfer,bind,Option.bind_eq_some,change_iff]
  apply exists_congr;intro a
  by_cases h : a.prior.b.units = 0 <;> simp [h]

def addressee (b : Box) (s : State) (x : Item Delivery) :=
  x.what.recipient == s.current.b.creditor ||
    x.what.recipient == target b x.time s.first s.history

def participant (s : State) (x : Item Delivery) :=
  {s.current.b with creditor:=x.what.recipient}.direct x

def discharge (b : Box) (s : State) (x : Item Delivery) :=
  if participant s x && addressee b s x then min s.current.b.units x.what.units else 0

theorem valid_iff (b : Box) (s : State) (x : Item Delivery) :
    0 < discharge b s x ↔ 0 < s.current.b.units ∧
    Qualifies {s.current.b with creditor:=x.what.recipient} x ∧
    (x.what.recipient=s.current.b.creditor ∨
      (Silent b x.time s.history ∧ s.first=x.what.recipient) ∨
      ∃ m, Final b x.time s.history m ∧ m.next=x.what.recipient) := by
  have eq : x.what.recipient = target b x.time s.first s.history ↔
      target b x.time s.first s.history = x.what.recipient := eq_comm
  simp only [←direct_iff,←target_iff,←eq]
  unfold discharge participant addressee
  split
  · next h =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    have z := ((direct_iff ..).mp h.1).2.2.2
    simp only [h.1,h.2,true_and,and_true]; omega
  · next h =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    simp [h]

def consume (b : Box) (s : State) (x : Item Delivery) :=
  let k := discharge b s x
  let current := s.current
  let own := x.what.recipient == current.b.creditor
  {s with current:={current with b:={current.b with units:=current.b.units-k}}
          toHolder:=s.toHolder + if own then k else 0
          toOthers:=s.toOthers + if own then 0 else k
          ineffective:=s.ineffective + (x.what.units-k)}

def uncertain (b : Box) (s : State) (t : Moment) (who : Person) :=
  !datesIn b t s.history || (who != s.current.b.creditor &&
    !steady b t s.history (addressed s.first who))

theorem determined (b s t who) : uncertain b s t who=false ↔
    (∀ m ∈ s.history,ConsistentDates b m t) ∧
      (who=s.current.b.creditor ∨
        ∀ k,Permitted b k t → (who=target k t s.first s.history ↔ who=target b t s.first s.history)) := by
  rw [←chainDates,←samePerson]
  by_cases h : who=s.current.b.creditor <;>
    cases v : datesIn b t s.history <;> cases g : steady b t s.history (addressed s.first who) <;>
      simp [uncertain,h,g,v]

def next (b : Box) (s : State) (x : Item Action) :=
  if x.deal != s.current.b.deal then none else
  match x.what with
  | .pass m c h => if m.date=x.time ∧ x.uid=m.id then transfer s m c h else none
  | .pay d => if uncertain b s x.time d.recipient then none else
       some (consume b s ⟨x.uid,x.deal,x.time,d⟩)

def run (b : Box) (s : State) : List (Item Action) → Option State
  | [] => some s
  | x::xs => (next b s x).bind (fun a => run b a xs)

def review (r : Right) (b : Box) (t : Moment) (xs : List (Item Action)) :=
  let es := xs.filter (fun x => x.time.through t)
  if Trace.ordered es then run b (beginAt r) es else none

inductive History (b : Box) : State → List (Item Action) → State → Prop where
  | empty (s : State) : History b s [] s
  | add (s v z : State) (x : Item Action) (xs : List (Item Action))
        (ok : next b s x = some v) (tail : History b v xs z) : History b s (x::xs) z

theorem run_iff (b : Box) (s : State) (es : List (Item Action)) (z : State) :
    run b s es = some z ↔ History b s es z := by
  induction es generalizing s with
  | nil =>
    constructor
    · intro h; cases h;exact .empty _
    · intro h;cases h;rfl
  | cons x xs ih =>
    simp only [run,Option.bind_eq_some,ih]
    constructor
    · rintro ⟨v,h,w⟩;exact .add _ _ _ _ _ h w
    · intro h;cases h;exact ⟨_,by assumption,by assumption⟩

theorem checked (r : Right) (b : Box) (t : Moment) (xs : List (Item Action)) (z : State) :
    review r b t xs = some z ↔
      let es := xs.filter (fun x => x.time.through t)
      Trace.Admissible es ∧ History b (beginAt r) es z := by
  unfold review
  dsimp only
  split
  · next h => simp [←Trace.ordered_iff,h,run_iff]
  · next h => simp [←Trace.ordered_iff,h]
end Dogma.Cession.Mail
