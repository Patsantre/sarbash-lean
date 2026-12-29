import Dogma.PromiseDeliveredTests
import Dogma.MortalDocket
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Personal.Promise.Death
open Natural



structure Notice where
  event : Mortal.Death
  proof : Mortal.Information
  learned : Moment

def state (f : File) (n : Notice) (t : Moment) :=
  let info := if n.learned.through t then n.proof else
    Mortal.Information.mk .unknown .unknown .unknown
  Mortal.unique (Mortal.alternatives info f.debt .debtor n.event t)

def listed (c : Cover) (f : File) (n : Notice) :=
  let d := n.event.happened
  c.signed.earlier d && f.born.earlier d && decide (c.guaranty.effectiveFrom ≤ d.day) &&
  c.guaranty.activeOn d.day &&
  eligible ⟨c.guaranty,f.debt,
    included c.guaranty c.words c.catalogue c.agreements c.signed f,none,0,c.spent⟩

def events (f : File) (n : Notice) (xs : List (Item Delivery)) (t : Moment) :=
  proper f t xs && f.debt.debtor == n.event.who && n.event.happened.through n.learned &&
  f.born.earlier n.event.happened && xs.all (fun x => x.time.earlier n.event.happened)

def history (c : Cover) (f : File) (n : Notice) (xs : List (Item Delivery)) (t : Moment) :=
  events f n xs t && listed c f n

def component (f : File) : Obligations.Surety.Component :=
  match f.debt.object with
  | .money _ => .principal
  | _ => .damages



def room (c : Cover) := c.guaranty.totalPaymentLimit.map (· - c.spent)
def inForce (c : Cover) (f : File) (n : Notice) :=
  listed c f n && c.guaranty.covers (component f) && room c != some 0

theorem capacity (c f n) : inForce c f n=true ↔
    listed c f n=true ∧ c.guaranty.covers (component f)=true ∧
    ∀ lim, c.guaranty.totalPaymentLimit=some lim → c.spent<lim := by
  cases p : c.guaranty.totalPaymentLimit <;> simp [inForce,room,p,and_assoc]
  omega


def principalOnly (f : File) (n : Notice) (xs : List (Item Delivery)) (t : Moment) :=
  let q := (balance f.debt t xs).openAmount
  if events f n xs t && state f n t == .established .ended && decide (0<q)
  then some q else none

structure Stop where
  principal : Key
  security : Key
  whenAt : Moment
  remaining : Nat
  deriving DecidableEq, Repr



def stop (c : Cover) (f : File) (n : Notice) (xs : List (Item Delivery)) (t : Moment) : Option Stop :=
  let b := balance f.debt t xs
  if events f n xs t && inForce c f n && state f n t == .established .ended && decide (0 < b.openAmount)
  then some ⟨f.debt.key,c.guaranty.id,n.event.happened,b.openAmount⟩ else none

theorem stopped (c f n xs t z) : stop c f n xs t = some z ↔
    events f n xs t = true ∧ inForce c f n = true ∧ state f n t = .established .ended ∧
    ∃ u, Received f.debt t xs u ∧ u < f.debt.units ∧
      z = ⟨f.debt.key,c.guaranty.id,n.event.happened,f.debt.units-u⟩ := by
  have pos (a b : Nat) : 0 < a-b ↔ b < a := by omega
  have iffStop (b : Bool) (u : Stop) :
      (if b then some u else none) = some z ↔ b = true ∧ z = u := by
    cases b <;> simp [eq_comm]
  simp only [stop,iffStop]
  simp only [balance,settle,← received_iff,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq,exists_eq_left',pos,and_assoc]

theorem attached (c f n xs t q) :
    stop c f n xs t=some ⟨f.debt.key,c.guaranty.id,n.event.happened,q⟩ ↔
    principalOnly f n xs t=some q ∧ listed c f n=true ∧
    c.guaranty.covers (component f)=true ∧
    ∀ lim, c.guaranty.totalPaymentLimit=some lim → c.spent<lim := by
  rw [← capacity]
  unfold stop principalOnly
  cases events f n xs t <;> cases inForce c f n <;>
    simp <;> split <;> simp_all

theorem resolved (f) (n : Notice) (t) (seen : n.learned.through t = true) :
    state f n t = .established .ended ↔
      Mortal.State.ended ∈ Mortal.alternatives n.proof f.debt .debtor n.event t ∧
      ∀ q ∈ Mortal.alternatives n.proof f.debt .debtor n.event t, q = .ended := by
  simp only [state,seen,if_true,Mortal.definite]

theorem personal (c f n xs t z) (ok : stop c f n xs t = some z) :
    f.debt.debtor = n.event.who ∧ n.event.happened.through t = true ∧
    ∀ x ∈ xs, x.time.earlier n.event.happened = true := by
  obtain ⟨a,_,b,_⟩ := (stopped ..).mp ok
  simp only [events,Bool.and_eq_true,List.all_eq_true] at a
  unfold state at b
  obtain ⟨d,p,k,_,_,_,s⟩ := (Mortal.possible ..).mp ((Mortal.definite ..).mp b).1
  have u := (Mortal.ends ..).mp s
  exact ⟨u.1,u.2.1,a.2⟩

structure Award where
  principal : Key
  loss : Key
  arose : Moment
  known : Moment
  currency : Key
  unpaid : Nat
  deriving DecidableEq, Repr



def previous (c : Cover) (f : File) (n : Notice) (xs : List (Item Delivery))
    (t : Moment) (a : Award) : Option Amount := do
  guard (history c f n xs t && state f n t == .established .ended)
  let d ← f.defaultAt
  guard (a.principal == f.debt.key && a.loss != a.principal &&
    d.through a.arose && a.arose.earlier n.event.happened &&
    a.arose.through a.known && a.known.through t &&
    (match f.debt.object with | .money _ => false | _ => true))
  let z ← read c f t xs ⟨.no,.no⟩ a.currency (some a.unpaid)
  return z.usual

theorem separate (c f n xs t a z) (h : previous c f n xs t a = some z) :
    history c f n xs t = true ∧ a.arose.earlier n.event.happened = true ∧
    a.loss ≠ f.debt.key ∧ ∃ y, read c f t xs ⟨.no,.no⟩ a.currency (some a.unpaid) = some y ∧
      y.usual = z := by
  cases v : f.defaultAt <;> simp [previous,v,guard,Option.bind_eq_some,and_assoc] at h
  obtain ⟨u,_,k,r,_,d,_,_,_,y,m,q⟩ := h
  exact ⟨u,d,by rw [←k];exact r,y,m,q⟩
end Dogma.Personal.Promise.Death
