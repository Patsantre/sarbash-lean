import Dogma.OffsetObstacles
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Offset.Register.Audit.Detail
open Portions

inductive Finding where
  | postpone | unknown | conflict | blocked | amount (decision : Decision)
  deriving Repr, DecidableEq

structure Report where
  right : Evidence
  obstacles : List Fault
  activeBars : List Stop
  passiveBars : List Stop
  leftActive : Nat
  leftPassive : Nat
  asked : Nat
  decision : Finding
  deriving Repr, DecidableEq

def found (p : Policy) (s : Ledger) (e : Event) (c : Copy) (f : Hearing.File) :=
  let v := stamped f c e
  if p.law.view.early=.carryForward then Finding.postpone else
  match Hearing.verdict p.law v e.time with
  | .unknown => .unknown
  | .conflict => .conflict
  | .no => .blocked
  | .yes => .amount (volume p s c f)

def describe (p : Policy) (s : Ledger) (e : Event) (c : Copy) (f : Hearing.File) : Report :=
  ⟨f.availableRight,failed (checks p.law (stamped f c e) e.time),
    f.d.active.bars,f.d.passive.bars,room s f.d.active,room s f.d.passive,c.text.amount,
    found p s e c f⟩

def Classifies (p : Policy) (s : Ledger) (e : Event) (c : Copy) (f : Hearing.File)
    (w : Finding) : Prop :=
  let l := failed (checks p.law (stamped f c e) e.time)
  let no := f.availableRight≠.conflict ∧ (f.availableRight=.no ∨ l≠[])
  match w with
  | .postpone => p.law.view.early=.carryForward
  | .unknown => p.law.view.early=.whenReceived ∧ f.availableRight=.unknown ∧ l=[]
  | .conflict => p.law.view.early=.whenReceived ∧ f.availableRight=.conflict
  | .blocked => p.law.view.early=.whenReceived ∧ no
  | .amount d => p.law.view.early=.whenReceived ∧ f.availableRight=.yes ∧ l=[] ∧ volume p s c f=d

theorem classify (p s e c f w) :
    (describe p s e c f).decision=w ↔ Classifies p s e c f w := by
  simp only [describe,found,verdict_iff,Classifies]
  have same : (stamped f c e).availableRight=f.availableRight := rfl
  rw [same]
  generalize failed _=xs
  cases p.law.view.early <;> cases f.availableRight <;> cases xs <;> cases w <;> simp

def outcome (f : Hearing.File) (c : Copy) : Finding → Option Change
  | .postpone | .unknown | .conflict | .amount .undecided => none
  | .amount (.posted n) => some (.net c.act f.d.active.b.key f.d.passive.b.key n)
  | _ => some (.stop c.act)



def Received (s : Ledger) (e : Event) (c : Copy) (who : Person) (f : Hearing.File) :=
  c.act=f.d.notice.uid ∧ c.text=f.d.notice.what ∧ e.deal=f.d.notice.deal ∧
  f.d.notice.what.received=none ∧ f.d.notice.time.through e.time=true ∧
  who=c.text.toParty ∧ s.seen c.act=false

theorem decision (p s e c who f) (ok : Received s e c who f) :
    decideAct p s e c who f=outcome f c (describe p s e c f).decision := by
  obtain ⟨a,b,d,u,v,w,k⟩ := ok
  rw [←b] at u
  simp only [describe,found,decideAct]
  cases t : p.law.view.early
  · cases h : Hearing.verdict p.law (stamped f c e) e.time <;>
      cases q : volume p s c f <;>
      unfold stamped at h <;> unfold volume at q <;>
      simp [←a,←b,d,u,v,w,k,t,outcome,h,q]
  · simp [←a,←b,d,u,v,w,k,t,outcome]

theorem unresolved (p s e c who f) (ok : Received s e c who f) :
    decideAct p s e c who f=none ↔
    let a := (describe p s e c f).decision
    a=.postpone ∨ a=.unknown ∨ a=.conflict ∨ a=.amount .undecided := by
  rw [decision _ _ _ _ _ _ ok]
  cases (describe p s e c f).decision with
  | amount d => cases d <;> simp [outcome]
  | _ => simp [outcome]

theorem openAmount (p s e c f) :
    (describe p s e c f).decision=.amount .undecided ↔
    p.law.view.early=.whenReceived ∧ f.availableRight=.yes ∧
    failed (checks p.law (stamped f c e) e.time)=[] ∧
    p.volume=.partialOpen ∧ 0<c.text.amount ∧
      c.text.amount<min (room s f.d.active) (room s f.d.passive) := by
  rw [classify]
  simp only [Classifies,volume]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  cases p.volume <;> simp [decideOn] <;> (repeat' split) <;> simp <;> omega

end Dogma.Offset.Register.Audit.Detail
