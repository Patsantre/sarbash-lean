import Dogma.OffsetOriginalRight
import Dogma.OffsetContext




set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace Dogma.Offset.Register.Audit.Catalog
abbrev Name := Deal × Key
def code (d k : Nat) := (d+k)*(d+k)+k
def number (p : Name) := code p.1 p.2
def id (b : Bond) : Name := (b.deal,b.key)
def serial (b : Bond) := code b.deal b.key

theorem increases (d k e i : Nat) (s : d+k<e+i) : code d k<code e i := by
  have t := Nat.mul_le_mul (Nat.succ_le_of_lt s) (Nat.succ_le_of_lt s)
  rw [Nat.succ_mul,Nat.mul_succ] at t
  unfold code
  omega

theorem collision (d k e i : Nat) : code d k=code e i ↔ d=e ∧ k=i := by
  refine ⟨fun u => ?_,by rintro ⟨rfl,rfl⟩;rfl⟩
  have a : d+k=e+i := by
    have b : ¬d+k<e+i := fun h => Nat.ne_of_lt (increases _ _ _ _ h) u
    have c : ¬e+i<d+k := fun h => Nat.ne_of_lt (increases _ _ _ _ h) u.symm
    omega
  unfold code at u
  rw [a] at u
  omega

theorem distinct (a b) : number a=number b ↔ a=b := by
  cases a;cases b;simp [number,collision]

def bond (b : Bond) : Bond := {b with key:=serial b}
def titleOf (x : Dates.Roles.Title) := {x with b:=bond x.b}
def encode (c : Claim) := {c with b:=bond c.b}

theorem preserves (a b) : bond a=bond b ↔ a=b := by
  constructor
  · intro h
    have eq := (collision ..).mp (congrArg Bond.key h)
    have copy : {bond a with key:=b.key}=b := by rw [h];rfl
    rw [←eq.2] at copy
    exact copy
  exact congrArg bond

def payment (d : Deal) (p : Delivery) := {p with forKey:=code d p.forKey}
def wire (w : Item Delivery) := {w with what:=payment w.deal w.what}

theorem direct (b w) : Qualifies (bond b) (wire w) ↔ Qualifies b w := by
  rw [←direct_iff,←direct_iff]
  simp only [Bond.direct,bond,wire,payment,serial,Bool.and_eq_true,beq_iff_eq,collision]
  simp [and_assoc,and_left_comm,and_comm]

def action (e : Event) : Event :=
  match e.what with
  | .payment y => {e with what:=.payment (payment e.deal y)}
  | .delivery .. => e

theorem eventTime (e : Event) :
    (action e).uid=e.uid ∧ (action e).time=e.time ∧ (action e).deal=e.deal := by
  cases k : e.what <;> simp [action,k]

theorem delivery (e k who) :
    (action e).what=.delivery k who ↔ e.what=.delivery k who := by
  cases a : e.what <;> simp [action,a]

theorem cut (es d) : through (es.map action) d=(through es d).map action := by
  unfold through
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.filter_cons,(eventTime e).2.1]
    split <;> simp [ih]

theorem ordered (es : List Event) : Trace.ordered (es.map action)=Trace.ordered es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,Trace.ordered,ih]
    apply congrArg (fun b => b && Trace.ordered es)
    rw [Bool.eq_iff_iff]
    simp [List.all_eq_true,List.mem_map,eventTime]
end Dogma.Offset.Register.Audit.Catalog
