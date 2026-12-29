import Dogma.CessionIdentity
set_option autoImplicit false
namespace Dogma.Cession



structure Bargain where
  fromParty : Person
  toParty : Person
  willGive : Bool
  willTake : Bool
  quantity : Nat
  deriving Repr, DecidableEq

def signed (m : Move) (c : Bargain) :=
  c.fromParty == m.old && c.toParty == m.next && c.willGive && c.willTake

structure Receipt where
  basis : Key
  delivery : Item Delivery
  attributed : Nat
  deriving Repr, DecidableEq

def payment (r : Right) (m : Move) (e : Receipt) :=
  e.basis == m.id && e.delivery.time == m.date && e.delivery.deal == r.b.deal &&
    e.delivery.what.forKey == r.b.key && e.delivery.what.giver == m.next &&
    e.delivery.what.recipient == m.old && e.delivery.what.object == r.b.object &&
    decide (0 < e.attributed ∧ e.attributed ≤ e.delivery.what.units)

def Paid (r : Right) (m : Move) (e : Receipt) :=
  e.basis = m.id ∧ e.delivery.time = m.date ∧ e.delivery.deal = r.b.deal ∧
    e.delivery.what.forKey = r.b.key ∧ e.delivery.what.giver = m.next ∧
    e.delivery.what.recipient = m.old ∧ e.delivery.what.object = r.b.object ∧
    0 < e.attributed ∧ e.attributed ≤ e.delivery.what.units

theorem paid_iff (r : Right) (m : Move) (e : Receipt) :
    payment r m e = true ↔ Paid r m e := by simp [payment,Paid,and_assoc]



structure Compensation where
  loss : Key
  title : Bond
  paid : Item Delivery
  deriving Repr, DecidableEq

inductive Funding where
  | surety (forDebt : Bond) (provider : Person)
  | pledger (forDebt : Bond) (provider : Person)
  | insurance (covered : Key) (record : Compensation) (responsible : Person)
  | third (statutoryCause : Bool)
  deriving Repr, DecidableEq

def supports (m : Move) : Funding → Bool
  | .surety k p | .pledger k p => k.key == m.key && p == m.next && p != m.debtor
  | .insurance a b responsible => a == b.loss && responsible == m.debtor
  | .third cause => cause

def Support (m : Move) : Funding → Prop
  | .surety k p | .pledger k p => k.key = m.key ∧ p = m.next ∧ p ≠ m.debtor
  | .insurance a b responsible => a = b.loss ∧ responsible = m.debtor
  | .third cause => cause = true

theorem support_iff (m : Move) (f : Funding) : supports m f = true ↔ Support m f := by
  cases f <;> simp [supports,Support,and_assoc]



def onMoney (b : Bond) :=
  b.conduct==.doAct && match b.object with
    | .money _ => true
    | _ => false

def kindOK (b : Bond) (e : Receipt) : Funding → Bool
  | .surety a _ | .pledger a _ => onMoney b && {a with units:=b.units}==b
  | .insurance _ d _ => onMoney b && d.title==b && d.paid==e.delivery &&
      e.attributed==e.delivery.what.units
  | .third .. => b.conduct==.doAct && e.attributed==e.delivery.what.units && decide (e.attributed ≤ b.units)

def Suitable (b : Bond) (e : Receipt) : Funding → Prop
  | .surety a _ | .pledger a _ => (b.conduct=.doAct ∧ ∃ c, b.object=.money c) ∧ {a with units:=b.units}=b
  | .insurance _ d _ => b.conduct=.doAct ∧ (∃ c, b.object=.money c) ∧ d.title=b ∧
      d.paid=e.delivery ∧ e.attributed=e.delivery.what.units
  | .third .. => b.conduct=.doAct ∧ e.attributed=e.delivery.what.units ∧ e.attributed ≤ b.units

theorem kind_iff (b : Bond) (e : Receipt) (f : Funding) : kindOK b e f=true ↔ Suitable b e f := by
  cases f <;> cases h : b.object <;> simp [kindOK,Suitable,onMoney,h,and_assoc]

structure Ban.Sale where
  enforcement : Bool
  bankruptcy : Bool
  deriving Repr, DecidableEq

inductive Basis where
  | agreement (c : Bargain)
  | inheritance (heir : Person) (accepted : Bool)
  | reorganization (successor : Person) (tookEffect : Bool) (allocated : Key)
  | court (authority operative : Bool) (winner : Person) (right : Key)
  | expense (f : Funding) (e : Receipt)
  | statute (named triggered : Bool) (beneficiary : Person) (portion : Nat)
  | auction (route : Ban.Sale) (recorded : Move) (sold : Bool) (portion : Nat)
  deriving Repr, DecidableEq

def dueTo (r : Right) (m : Move) : Basis → Bool
  | .agreement c => signed m c
  | .inheritance heir accepted => heir == m.next && accepted
  | .reorganization n ok k => n == m.next && ok && k == m.key
  | .court permit order n k => permit && order && n == m.next && k == m.key
  | .expense f e => supports m f && payment r m e && kindOK r.b e f
  | .statute given happened p _ => given && happened && p == m.next
  | .auction route recorded sold _ =>
      (route.enforcement || route.bankruptcy) && recorded == m && sold

def Trigger (r : Right) (m : Move) : Basis → Prop
  | .agreement c =>
    c.fromParty = m.old ∧ c.toParty = m.next ∧ c.willGive = true ∧ c.willTake = true
  | .inheritance p a => p = m.next ∧ a = true
  | .reorganization n ok k => n = m.next ∧ ok = true ∧ k = m.key
  | .court permit order p k => permit = true ∧ order = true ∧ p = m.next ∧ k = m.key
  | .expense f e => Support m f ∧ Paid r m e ∧ Suitable r.b e f
  | .statute given happened p _ => given = true ∧ happened = true ∧ p = m.next
  | .auction route recorded sold _ =>
      (route.enforcement=true ∨ route.bankruptcy=true) ∧ recorded=m ∧ sold=true

theorem trigger_iff (r : Right) (m : Move) (b : Basis) :
    dueTo r m b = true ↔ Trigger r m b := by
  cases b <;> simp [dueTo,Trigger,signed,paid_iff,support_iff,kind_iff,and_assoc]

def count (r : Right) : Basis → Nat
  | .agreement c => min r.b.units c.quantity
  | .expense _ e => min r.b.units e.attributed
  | .statute _ _ _ n | .auction _ _ _ n => min r.b.units n
  | _ => r.b.units

theorem ceiling (r : Right) (b : Basis) : count r b ≤ r.b.units := by
  cases b <;> simp [count] <;> omega

def consentRequired (statute contract : Bool) := statute || contract

def assent (statute contract given : Bool) := !consentRequired statute contract || given

theorem assent_iff (a b c : Bool) :
    assent a b c = true ↔ c = true ∨ a = false ∧ b = false := by
  cases a <;> cases b <;> cases c <;> decide




structure Event where
  move : Move
  cause : Basis
  known : Option Moment
  deriving Repr, DecidableEq

def certain (e : Event) (cut : Moment) :=
  e.known.any (fun d => e.move.date.through d && d.through cut)

def change (r : Right) (e : Event) (cut : Moment) (permitted : Bool) : Option Share :=
  if certain e cut && inspect r e.move cut == .pass && dueTo r e.move e.cause &&
     decide (0 < count r e.cause) && permitted
  then some (splitAt r e.move (count r e.cause)) else none

def Change (r : Right) (e : Event) (cut : Moment) (permitted : Bool) (s : Share) :=
  (∃ d, e.known = some d ∧ e.move.date.through d = true ∧ d.through cut = true) ∧
    e.move.date.through cut = true ∧ Matches r e.move ∧ 0 < r.b.units ∧ r.char = .ordinary ∧
    Trigger r e.move e.cause ∧ 0 < count r e.cause ∧ permitted = true ∧
    Split r e.move (count r e.cause) s

theorem change_iff (r : Right) (e : Event) (cut : Moment) (permitted : Bool) (s : Share) :
    change r e cut permitted = some s ↔ Change r e cut permitted s := by
  unfold change certain Change
  cases e.known <;> simp [Option.any,pass_iff,trigger_iff,split_iff,and_assoc]

theorem immutable (r : Right) (e : Event) (t : Moment) (p : Bool) (s : Share)
    (ok : change r e t p = some s) :
    s.acquired.b.units+s.prior.b.units = r.b.units ∧ s.acquired.b.debtor = r.b.debtor ∧
    s.acquired.terms = r.terms ∧ s.source = e.move.id ∧ s.atDate = e.move.date := by
  obtain ⟨_,_,_,_,_,_,_,_,z⟩ := (change_iff ..).mp ok
  obtain ⟨a,b,_,_,c,_⟩ := remains r e.move _ s z (ceiling r e.cause)
  exact ⟨a,b,c,z.2.2⟩

theorem fixed (r : Right) (e : Event) (t : Moment) (p : Bool)
    (h : r.char ≠ .ordinary) : change r e t p = none := by
  cases w : change r e t p with
  | none => rfl
  | some s => exact False.elim (h ((change_iff ..).mp w).2.2.2.2.1)

theorem funded (r : Right) (m : Move) (f : Funding) (e : Receipt) (d : Option Moment)
    (t : Moment) (s : Share) (ok : change r ⟨m,.expense f e,d⟩ t true = some s) :
    Paid r m e ∧ Support m f ∧ s.acquired.b.units ≤ e.delivery.what.units ∧
      s.acquired.b.units ≤ r.b.units ∧
      (s.acquired.b.units = e.attributed ∨ s.acquired.b.units = r.b.units) := by
  obtain ⟨_,_,_,_,_,⟨hf,he,_⟩,_,_,_,eq,_⟩ := (change_iff ..).mp ok
  refine ⟨he,hf,?_⟩
  have b : e.attributed ≤ e.delivery.what.units := he.2.2.2.2.2.2.2.2
  rw [eq];simp only [count];omega
theorem indemnified (r m e d t s c w person permitted)
    (ok : change r ⟨m,.expense (.insurance c w person) e,d⟩ t permitted = some s) :
    w.loss=c ∧ w.title=r.b ∧ w.paid=e.delivery ∧ r.b.conduct=.doAct ∧
    (∃ k, r.b.object=.money k) ∧ person=r.b.debtor ∧
    s.acquired.b.units=min w.paid.what.units r.b.units ∧
      s.prior.b.units=r.b.units-w.paid.what.units := by
  obtain ⟨_,_,same,_,_,⟨⟨h,u⟩,_,a,cash,i,y,b⟩,_,_,rest,moved,_⟩ := (change_iff ..).mp ok
  refine ⟨h.symm,i,y,a,cash,u.trans same.2.2.1.symm,?_⟩
  simp only [rest,moved,count,y,b]
  constructor <;> omega

theorem thirdBound (r m e d t s cause permitted)
    (ok : change r ⟨m,.expense (.third cause) e,d⟩ t permitted = some s) :
    e.attributed=e.delivery.what.units ∧ e.delivery.what.units ≤ r.b.units ∧
      s.acquired.b.units=e.delivery.what.units := by
  obtain ⟨_,_,_,_,_,⟨_,_,_,eq,le⟩,_,_,_,q,_⟩ := (change_iff ..).mp ok
  rw [q]
  exact ⟨eq,eq ▸ le,(Nat.min_eq_right le).trans eq⟩

theorem sameSecurity (r m e d t s a provider f p)
    (src : f=.surety a provider ∨ f=.pledger a provider)
    (ok : change r ⟨m,.expense f e,d⟩ t p = some s) :
    {a with units:=r.b.units}=r.b ∧ provider=m.next ∧ e.delivery.what.object=a.object ∧
      e.delivery.deal=a.deal := by
  obtain ⟨_,_,_,_,_,⟨u,v,w⟩,_,_⟩ := (change_iff ..).mp ok
  have eq : {a with units:=r.b.units}=r.b ∧ provider=m.next := by
    rcases src with h|h <;> subst f <;> exact ⟨w.2,u.2.1⟩
  refine ⟨eq.1,eq.2,?_,?_⟩
  · have e1 := congrArg Bond.object eq.1.symm
    exact v.2.2.2.2.2.2.1.trans e1
  have e2 := congrArg Bond.deal eq.1.symm
  exact v.2.2.1.trans e2

theorem noExpense (r m e d t f p) (h : r.b.conduct=.abstain) :
    change r ⟨m,.expense f e,d⟩ t p = none := by
  cases g : change r ⟨m,.expense f e,d⟩ t p with
  | none => rfl
  | some s =>
    have q := ((change_iff ..).mp g).2.2.2.2.2.1.2.2
    cases f <;> simp [Suitable,h] at q
end Dogma.Cession
