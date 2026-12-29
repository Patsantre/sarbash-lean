import Dogma.SuretyRefusal
import Dogma.PromiseReceipts
import Dogma.CashDesignation



set_option autoImplicit false
namespace Dogma.Personal.Refusal.Receipt
open Promise Receipts
structure Run where
  initial : List (Item Delivery)
  offer : Request
  refusal : Denial
  further : List (Item Delivery)
  cut : Moment

def apart (a : Run) :=
  let o := a.offer.offered
  a.initial.all (fun e => e.time.earlier o.time && e.uid != o.uid) &&
  a.further.all (fun e => a.refusal.when_.earlier e.time && e.uid != o.uid) &&
  o.time.earlier a.refusal.when_ && a.refusal.when_.through a.cut

def debt (f : File) (p : View) := {f.debt with units:=p.account.openAmount}
def clear (c : Cover) (f : File) (a : Run) (p : View) :=
  stops (debt f p) c.guaranty.surety a.offer a.refusal.when_ [a.refusal]
structure Report where
  tendered : View
  cash : Account
  ceased : Bool
  against : Option Suit
  deriving Repr, DecidableEq

def result (c : Cover) (f : File) (a : Run) (p q : View) : Report :=
  ⟨p,q.account,clear c f a p,if clear c f a p then none else q.request⟩

def current (f : File) (k : Key) (p : View) : DebtBalance :=
  ⟨f,f.debt,k,p.account.openAmount,.principal⟩

def security (c : Cover) (x : DebtBalance) (t : Moment) :=
  Cash.Designation.attaches c x t && decide (0 < amount (prepare c x t) x.due)

def check (c : Cover) (f : File) (k : Key) (a : Run) :=
  (evaluate c f k a.offer.offered.time a.initial).bind fun p =>
  (evaluate c f k a.cut (a.initial++a.further)).bind fun q =>
    if apart a && security c (current f k p) a.offer.offered.time &&
        security c (current f k p) a.refusal.when_
    then some (result c f a p q) else none

theorem origin (c f k a z) : check c f k a=some z ↔
    ∃ p q, evaluate c f k a.offer.offered.time a.initial=some p ∧
      evaluate c f k a.cut (a.initial++a.further)=some q ∧
      apart a=true ∧ security c (current f k p) a.offer.offered.time=true ∧
      security c (current f k p) a.refusal.when_=true ∧
      z=result c f a p q := by
  simp only [check,Option.bind_eq_some]
  refine exists_congr fun p => ?_
  rw [←exists_and_left]
  refine exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ => ?_
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    simp [h.1.1,h.1.2,h.2,eq_comm]
  rename_i h
  simp only [Bool.and_eq_true,and_assoc] at h
  simp [and_assoc,h]
  exact fun j b g _ => h ⟨j,b,g⟩

theorem coverage (c f k a z) (ok : check c f k a=some z) :
    let x := current f k z.tendered
    0<z.tendered.account.openAmount ∧ ∀ t, t=a.offer.offered.time ∨ t=a.refusal.when_ →
      Cash.Designation.attaches c x t=true ∧ 0 < amount (prepare c x t) x.due := by
  obtain ⟨p,q,_,_,_,u,v,rfl⟩ := (origin ..).mp ok
  simp only [security,Bool.and_eq_true,decide_eq_true_eq] at u v
  refine ⟨?_,?_⟩
  · have h := u.2
    change 0<amount _ p.account.openAmount at h
    change 0<p.account.openAmount
    unfold amount at h
    omega
  · rintro t (rfl|rfl)
    · exact u
    · exact v

theorem book (c f k a z) (ok : check c f k a=some z) :
    (∃ n, Received f.debt a.offer.offered.time a.initial n ∧
      Balances f.debt.units n z.tendered.account) ∧
    (∃ m, Received f.debt a.cut (a.initial++a.further) m ∧ Balances f.debt.units m z.cash) ∧
    (∀ e ∈ a.initial, e.uid≠a.offer.offered.uid) ∧
    (∀ e ∈ a.further, e.uid≠a.offer.offered.uid) := by
  obtain ⟨p,q,x,y,h,_,_,rfl⟩ := (origin ..).mp ok
  obtain ⟨_,n,u,v,_⟩ := (evaluate_iff ..).mp x
  obtain ⟨_,m,s,t,_⟩ := (evaluate_iff ..).mp y
  simp only [apart,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,and_assoc] at h
  exact ⟨⟨n,u,v⟩,⟨m,s,t⟩,fun e b => (h.1 e b).2,fun e b => (h.2.1 e b).2⟩

theorem termination (c f k a z) (ok : check c f k a=some z) :
    (z.ceased=true ↔ good (debt f z.tendered) c.guaranty.surety a.offer=true ∧
      a.refusal.proposal=a.offer.offered.uid ∧ a.refusal.byWhom=f.debt.creditor) ∧
    (z.ceased=true → z.against=none) := by
  obtain ⟨_,_,_,_,h,_,_,rfl⟩ := (origin ..).mp ok
  simp only [apart,Bool.and_eq_true] at h
  have same : a.refusal.when_.through a.refusal.when_=true :=
    (Moment.through_iff ..).mpr (by omega)
  constructor
  · simp [result,clear,stops,h.1.2,same,debt,and_assoc]
  · simp only [result]
    intro yes
    rw [if_pos yes]
end Dogma.Personal.Refusal.Receipt
