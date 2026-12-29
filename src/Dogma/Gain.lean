import Dogma.Performance




set_option autoImplicit false
namespace Dogma.Gain

structure Damage where
  property : Key
  owner : Person
  actor : Person
  caused : Bool
  wrongful : Bool
  harm : Nat
  deriving Repr, DecidableEq

def indemnity (e : Item Damage) : Option Bond :=
  let a := e.what
  if a.caused && a.wrongful && a.actor != a.owner && decide (0 < a.harm) then
    some ⟨e.uid,e.deal,e.uid,.injury,a.actor,a.owner,.doAct,.money 1,a.harm⟩
  else none

def Repair (e : Item Damage) (b : Bond) : Prop :=
  let a := e.what
  a.actor ≠ a.owner ∧ a.caused = true ∧ a.wrongful = true ∧ 0 < a.harm ∧
  b = ⟨e.uid,e.deal,e.uid,.injury,a.actor,a.owner,.doAct,.money 1,a.harm⟩

theorem indemnity_iff (e : Item Damage) (b : Bond) :
    indemnity e = some b ↔ Repair e b := by
  simp [indemnity,Repair,eq_comm (a:=b),and_assoc,and_left_comm,and_comm]



structure Transfer where
  sender : Person
  recipient : Person
  currency : Nat
  delivered : Nat
  supported : Nat
  onSenderAccount : Bool
  deriving Repr, DecidableEq

def recover (e : Item Transfer) : Option Bond :=
  let a := e.what
  let excess := a.delivered - a.supported
  if a.sender != a.recipient && a.onSenderAccount && decide (0 < excess) then
    some ⟨e.uid,e.deal,e.uid,.enrichment,a.recipient,a.sender,.doAct,.money a.currency,excess⟩
  else none

def Unjust (e : Item Transfer) (b : Bond) : Prop :=
  let a := e.what
  a.sender ≠ a.recipient ∧ a.onSenderAccount = true ∧
    ∃ n, 0 < n ∧ a.supported + n = a.delivered ∧
    b = ⟨e.uid,e.deal,e.uid,.enrichment,a.recipient,a.sender,.doAct,.money a.currency,n⟩

theorem recover_iff (e : Item Transfer) (b : Bond) :
    recover e = some b ↔ Unjust e b := by
  simp only [recover,Unjust]
  constructor
  · split
    · next h =>
      simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h
      intro k
      exact ⟨h.1.1,h.1.2,_,h.2,by omega,(Option.some.inj k).symm⟩
    · intro h; cases h
  · rintro ⟨ne,on,n,pos,h,rfl⟩
    have s : e.what.delivered - e.what.supported = n := by omega
    simp [s,ne,on,pos]

def payment (n m : Nat) : Item Transfer :=
  ⟨4,7,⟨5,1⟩,⟨10,20,1,n,m,true⟩⟩

theorem payment_limits :
    recover (payment 6 0) = some ⟨4,7,4,.enrichment,20,10,.doAct,.money 1,6⟩ ∧
    recover (payment 6 6) = none ∧
    recover (payment 6 5) = some ⟨4,7,4,.enrichment,20,10,.doAct,.money 1,1⟩ ∧
    recover {payment 6 0 with what := {(payment 6 0).what with onSenderAccount := false}} = none ∧
    indemnity ⟨4,7,⟨5,1⟩,⟨8,20,10,true,true,6⟩⟩ =
      some ⟨4,7,4,.injury,10,20,.doAct,.money 1,6⟩ ∧
    indemnity ⟨4,7,⟨5,1⟩,⟨8,20,10,false,true,6⟩⟩ = none := by decide



theorem unknown_basis (n : Nat) (h : 0 < n) :
    recover (payment n 0) ≠ recover (payment n n) := by
  simp [payment,recover,h]



inductive Material where | animals | timber
  deriving Repr, DecidableEq

structure Holdings where
  left : Nat
  right : Nat
  deriving Repr, DecidableEq

def Conserves (a b : Holdings) : Prop := a.left + a.right = b.left + b.right

def shifts (a b : Holdings) : Nat × Nat :=
  (b.left-a.left,b.right-a.right)

theorem shifts_iff (a b : Holdings) (l r : Nat) (h : Conserves a b) :
    shifts a b = (l,r) ↔
    ((b.left = a.left + l ∧ a.right = b.right + l ∧ r = 0) ∨
     (b.right = a.right + r ∧ a.left = b.left + r ∧ l = 0)) := by
  simp only [shifts,Prod.mk.injEq]
  unfold Conserves at h
  omega

theorem neutral_iff (a b : Holdings) (h : Conserves a b) :
    shifts a b = (0,0) ↔ a = b := by
  rw [shifts_iff _ _ _ _ h]
  cases a; cases b; simp; omega

theorem mix_is_not_enough (kind : Material) :
    ¬∃ f : Material → Holdings → Nat × Nat,
      ∀ a b, Conserves a b → f kind a = shifts a b := by
  rintro ⟨f,g⟩
  have one : f kind ⟨1,1⟩ = (1,0) := g ⟨1,1⟩ ⟨2,0⟩ (by unfold Conserves; decide)
  have two : f kind ⟨1,1⟩ = (0,1) := g ⟨1,1⟩ ⟨0,2⟩ (by unfold Conserves; decide)
  cases one.symm.trans two

theorem restored :
    shifts ⟨1,1⟩ ⟨2,0⟩ = (1,0) ∧ shifts ⟨1,1⟩ ⟨1,1⟩ = (0,0) ∧
    shifts ⟨1,1⟩ ⟨0,2⟩ = (0,1) := by decide




def restore (e : Item Delivery) : Bond :=
  ⟨e.uid,e.deal,e.uid,.restitution,e.what.recipient,e.what.giver,
    .doAct,e.what.object,e.what.units⟩

def restitute (d : Deal) (invalid : Bool) (es : List (Item Delivery)) :=
  (es.filter (fun e => invalid && e.deal == d && e.what.giver != e.what.recipient &&
      decide (0 < e.what.units))).map restore

theorem restitution_iff (d : Deal) (invalid : Bool) (es : List (Item Delivery)) (b : Bond) :
    b ∈ restitute d invalid es ↔
    ∃ e ∈ es, invalid = true ∧ e.deal = d ∧ e.what.giver ≠ e.what.recipient ∧
      0 < e.what.units ∧
      b = ⟨e.uid,d,e.uid,.restitution,e.what.recipient,e.what.giver,.doAct,
        e.what.object,e.what.units⟩ := by
  simp only [restitute,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq,
    bne_iff_ne,decide_eq_true_eq,and_assoc]
  apply exists_congr
  intro e
  by_cases h : e.deal = d <;> simp [h,restore,eq_comm (a:=b)]

def left : Item Delivery := ⟨2,7,⟨1,2⟩,⟨1,10,20,.thing 4,1⟩⟩
def right : Item Delivery := ⟨3,7,⟨1,3⟩,⟨2,20,10,.money 1,6⟩⟩

theorem both_directions :
    restitute 7 true [left,right] = [restore left,restore right] ∧
    restitute 7 true [left] = [restore left] ∧
    restitute 7 true [] = [] ∧
    restitute 7 false [left,right] = [] ∧
    restitute 8 true [left,right] = [] := by decide

end Dogma.Gain
