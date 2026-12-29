import Dogma.GuaranteeProject
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Dogma.Guarantee.Settlement.Movement
open Call Ledger





inductive Term where
  | plain
  | deadline (d fresh : Nat)
  | more
  | less
  deriving DecidableEq

structure Plan where
  debt : Bond
  more : Bond
  request : Order
  term : Term
  face : Nat
  cash : List (Item Delivery)
  complete : Evidence

def formula (b a : Key) (n : Nat) : Term → Price
  | .plain => .fixed n
  | .deadline d k => .fromDay d (.fixed n) (.fixed k)
  | .more => .add (.fixed n) (.observed a)
  | .less => .subtract (.fixed n) (.observed b)
def amountAt (x : Plan) (t : Moment) : Nat :=
  match x.term with
  | .plain => x.face
  | .deadline d n => if t.day<d then x.face else n
  | .more => x.face+volume x.more t x.cash
  | .less => x.face-volume x.debt t x.cash

def feed (x : Plan) (t : Moment) : Feed := fun k d =>
  if d=t.day then
    if k=x.debt.key then some (volume x.debt t x.cash)
    else if k=x.more.key then some (volume x.more t x.cash)
    else none
  else none
def text (x : Plan) := formula x.debt.key x.more.key x.face x.term
theorem price (x t) (h : x.term=.more → x.debt.key≠x.more.key) :
    resolve (feed x t) t.day (text x)=some (amountAt x t) := by
  apply retains
  unfold text amountAt
  cases u : x.term <;> simp [formula,Obligations.IndependentGuarantee.Quantity.eval,feed]
  · split <;> rfl
  · simp [Ne.symm (h u)]

def received (x : Plan) (e : Item Payment) := x.cash.filter (fun a => a.time.through e.time)
def valid (x : Plan) (p : File) (f : Request) (e : Item Payment) :=
  issue .applicant p.original x.debt x.request && moneyFor x.debt.object p.original.object &&
  p.original.quantity==text x && x.debt.conduct==Mode.doAct && (x.term != .more || x.debt.key != x.more.key) &&
  x.debt.units==x.face && decide (0<x.face) &&
  e.uid != f.main.demand && x.debt.basis==Ground.agreement &&
  (x.term != .more || (x.more.basis==Ground.agreement && x.more.deal==x.debt.deal && x.more.source==x.debt.source &&
  x.more.debtor==x.debt.creditor && x.more.creditor==x.debt.debtor &&
  x.more.object==x.debt.object && x.more.conduct==Mode.doAct && decide (volume x.more e.time x.cash≤x.more.units))) &&
  ((x.term != .more && x.term != .less) || x.complete==.yes) && Trace.ordered (received x e) &&
  (received x e).all (fun a => a.uid != e.uid && a.uid != f.main.demand && a.time != e.time)

def settleFor (x p f e t) :=
  if valid x p f e then
    (run p f e t (feed x e.time) (fun _ => false)).toOption
  else none

theorem payment (x p f e t z) :
    settleFor x p f e t=some z ↔ valid x p f e=true ∧
      transfer p f e t=true ∧ issuedFor p f=true ∧ p.original.issued.day≤p.original.last ∧
      f.subject=p.original.object ∧
      (ordinary p f (fun _ => false) && Unified.monetary p.original.object)=true ∧
      Unified.withInspection (view p (amountAt x e.time)) f e t=some z := by
  have w : settleFor x p f e t=some z ↔ valid x p f e=true ∧
      run p f e t (feed x e.time) (fun _ => false)=.ok z := by
    unfold settleFor
    cases valid x p f e <;> cases run p f e t (feed x e.time) (fun _ => false) <;>
      simp [Except.toOption]
  rw [w,run_iff]
  apply and_congr_right
  intro h
  have a : p.original.quantity=text x ∧ (x.term=.more → x.debt.key≠x.more.key) := by
    simp only [valid,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.or_eq_true,and_assoc] at h
    exact ⟨h.2.2.1,fun u => h.2.2.2.2.1.resolve_left (fun v => v u)⟩
  simp [Logged,a.1,price _ _ a.2,Option.some.injEq,exists_eq_left]
theorem checked (x p f e t z) (h : settleFor x p f e t=some z) :
    e.uid≠f.main.demand ∧ x.debt.basis=.agreement ∧
    (x.term=.more → x.more.basis=.agreement ∧ x.debt.key≠x.more.key) ∧
    Trace.Admissible (received x e) ∧
    ∀ a ∈ received x e, a.uid≠e.uid ∧ a.uid≠f.main.demand ∧ a.time≠e.time := by
  have g := ((payment ..).mp h).1
  simp only [valid,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.or_eq_true,and_assoc,
    List.all_eq_true,Trace.ordered_iff] at g
  obtain ⟨_,_,_,_,keys,_,_,diff,b,u,_,l,q⟩ := g
  exact ⟨diff,b,fun y => ⟨(u.resolve_left (fun j => j y)).1,
    keys.resolve_left (fun j => j y)⟩,l,q⟩
end Dogma.Guarantee.Settlement.Movement
