import Dogma.WorkOrThing




set_option autoImplicit false
namespace Dogma.Redress.Chattel.Office
open Replacement (Title real)

structure Writ where
  uid : Key
  pronounced : Moment
  effective : Moment
  authority : Bool
  official : Person
  obligation : Bond
  item : Key
  terms : Key
  title : Title
  ground : Why
  stay : Option Moment
  deriving DecidableEq,Repr

def concerns (w : Writ) (f : File) (x : Claim) (k : Why) :=
  w.pronounced==f.cut && f.cut.through w.effective && w.authority &&
  w.official != x.debt.debtor && w.official != x.debt.creditor &&
  w.obligation==x.debt && w.item==x.thing && w.terms==x.terms &&
  w.title==x.title && w.ground==k

def Award (w : Writ) (f : File) (x : Claim) (k : Why) :=
  w.pronounced=f.cut ∧ f.cut.through w.effective=true ∧ w.authority=true ∧
  w.official≠x.debt.debtor ∧ w.official≠x.debt.creditor ∧
  w.obligation=x.debt ∧ w.item=x.thing ∧ w.terms=x.terms ∧
  w.title=x.title ∧ w.ground=k

theorem authority (w f x k) : concerns w f x k=true ↔ Award w f x k := by
  simp [concerns,Award,and_assoc]

structure Record where
  docket : Key
  debt : Key
  item : Key
  byOfficer : Person
  outOf : Person
  into : Person
  terms : Key
  title : Title
  rightsProtected : Bool
  personalForce : Bool
  deriving DecidableEq,Repr

structure Other where
  thing : Key
  fromDebtor : Person
  recipient : Person
  title : Title
  acquired : Bool
  deriving DecidableEq,Repr

inductive Change where
  | move (r : Record)
  | alienated (r : Other)
  deriving DecidableEq,Repr

abbrev Log := List (Item Change)
def known (xs : Log) (t : Moment) := xs.filter fun e => e.time.through t

def witness (w : Writ) (p q : Person) : Record :=
  ⟨w.uid,w.obligation.key,w.item,w.official,p,q,w.terms,w.title,true,false⟩

def act (w : Writ) (s : Nature.Suit) (e : Item Change) (p q : Person) :=
  e.uid != w.uid && e.deal==w.obligation.deal &&
    w.effective.earlier e.time && w.stay.all (fun u => e.time.earlier u) &&
    Nature.alive s e.time && e.what==.move (witness w p q)

def Official (w : Writ) (s : Nature.Suit) (e : Item Change) (p q : Person) :=
  e.uid≠w.uid ∧ e.deal=w.obligation.deal ∧ w.effective.earlier e.time=true ∧
    (∀ u,w.stay=some u → e.time.earlier u=true) ∧ Nature.alive s e.time=true ∧
    e.what=.move ⟨w.uid,w.obligation.key,w.item,w.official,p,q,w.terms,w.title,true,false⟩

theorem action (w s e p q) : act w s e p q=true ↔ Official w s e p q := by
  cases d : w.stay <;> simp [act,Official,d,Option.all,witness,and_assoc]

def removed (w : Writ) (s : Nature.Suit) (e : Item Change) :=
  act w s e w.obligation.debtor w.official
def handed (w : Writ) (s : Nature.Suit) (e : Item Change) :=
  act w s e w.official w.obligation.creditor

def other (w : Writ) (e : Item Change) :=
  match e.what with
  | .move _ => false
  | .alienated h =>
    e.uid != w.uid && e.deal != w.obligation.deal && h.thing==w.item &&
    h.fromDebtor==w.obligation.debtor && h.recipient != w.obligation.creditor &&
    h.recipient != h.fromDebtor && h.recipient != w.official &&
    h.acquired && real h.title && w.pronounced.earlier e.time

inductive Stage where
  | ordered
  | held
  | received
  | unavailable
  deriving DecidableEq,Repr

def progress (w : Writ) (s : Nature.Suit) : Log → Option Stage
  | [] => some .ordered
  | [e] => if removed w s e then some .held else if other w e then some .unavailable else none
  | [e,h] =>
    if e.uid != h.uid && e.time.earlier h.time && removed w s e && handed w s h
    then some .received else none
  | _ => none

def Completed (w : Writ) (s : Nature.Suit) (xs : Log) :=
  ∃ e h,xs=[e,h] ∧ e.uid≠h.uid ∧ e.time.earlier h.time=true ∧
    Official w s e w.obligation.debtor w.official ∧
    Official w s h w.official w.obligation.creditor

theorem receipt (w s xs) : progress w s xs=some .received ↔ Completed w s xs := by
  match xs with
  | [] => simp [progress,Completed]
  | [e] => cases i : removed w s e <;> cases j : other w e <;> simp [progress,Completed,i,j]
  | [e,h] => simp [progress,Completed,removed,handed,action,and_assoc]
  | a::b::c::ys => simp [progress,Completed]

theorem stopped (w s e xs) (q : other w e=true) :
    progress w s (e::xs)≠some .received ∧ progress w s [e]=some .unavailable := by
  have n : removed w s e=false := by
    cases h : e.what <;> simp [other,h] at q <;> simp [removed,act,h]
  constructor
  · rw [Ne,receipt]
    unfold removed at n
    simp [Completed,←action,n]
    rintro _ _ rfl
    simp [n]
  · simp [progress,n,q]

end Dogma.Redress.Chattel.Office
