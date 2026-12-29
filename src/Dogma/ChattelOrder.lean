import Dogma.Chattel
import Dogma.Distinct
set_option autoImplicit false
namespace Dogma.Redress.Chattel
open Replacement



inductive Holding where
  | debtor | unavailable | custody (accessible : Bool)
  | acquired (who : Person) (under : Title) (accessible : Bool)
  deriving Repr, DecidableEq
inductive Control where | direct | throughDebtor deriving Repr, DecidableEq
def reachable (v : Control) : Holding → Bool
  | .debtor => true
  | .unavailable => false
  | .custody a => v==.throughDebtor && a
  | .acquired _ r a => !real r && v==.throughDebtor && a

structure Request where
  suit : Nature.Suit
  terms : Key
  safeguarded : Bool
  deriving Repr, DecidableEq

def regular (f : File) (xs : List Claim) :=
  Many.distinct (xs.map (fun x => x.debt.key)) && xs.all (dates f)

inductive Timeliness where | atDecision | mature | expired
  deriving Repr, DecidableEq

def dateAllowed (m : Timeliness) (f : File) (c : Claim) :=
  c.due.inside c.high f.cut &&
    (m != .expired || c.due.earlier f.cut) &&
    c.filed.all (fun t => match m with
      | .atDecision => true
      | .mature => c.due.through t
      | .expired => c.due.earlier t)

theorem dateAllowed_iff (m f c) :
    dateAllowed m f c=true ↔ c.due.inside c.high f.cut=true ∧
    (m=.expired → c.due.earlier f.cut=true) ∧
    ∀ t, c.filed=some t → (m=.mature → c.due.through t=true) ∧
      (m=.expired → c.due.earlier t=true) := by
  cases m <;> cases h : c.filed <;> simp [dateAllowed,h,Option.all,and_assoc]

def orderWith (m : Timeliness) (v : Control) (k : ProofState) (f : File) (xs : List Claim) (x : Claim)
    (h : Holding) (r : Request) : Option Why :=
  if regular f xs && (xs.filter (live f)).all (dateAllowed m f) &&
      r.suit.due==x.due && reachable v h && r.safeguarded && r.suit.obligation==x.debt &&
      r.terms==x.terms && Nature.accepts ⟨.permission,.lastResort⟩ r.suit f.cut .seizure &&
      decide (x ∈ xs) && live f x then byClaim k (xs.filter (live f)) x else none

def order := orderWith .mature

theorem order_iff (v k f xs x h r w) (m := Timeliness.mature) :
    orderWith m v k f xs x h r=some w ↔
    Many.Distinct (xs.map (fun x => x.debt.key)) ∧ (∀ y ∈ xs, dates f y=true) ∧
    (∀ y ∈ xs, Right f y → dateAllowed m f y=true) ∧ r.suit.due=x.due ∧
    reachable v h=true ∧ r.safeguarded=true ∧ r.suit.obligation=x.debt ∧ r.terms=x.terms ∧
    Nature.accepts ⟨.permission,.lastResort⟩ r.suit f.cut .seizure=true ∧
    x ∈ xs ∧ Right f x ∧ byClaim k (xs.filter (live f)) x=some w := by
  have law (b : Bool) (z : Option Why) : (if b then z else none)=some w ↔ b=true ∧ z=some w := by
    cases b <;> simp
  unfold orderWith
  rw [law]
  simp [regular,Many.distinct_iff,List.all_eq_true,live_iff,List.mem_filter,and_imp,and_assoc]

theorem third (v k f xs x z t a r) (p : t=Title.owner ∨ t=.economic ∨ t=.operational) :
    order v k f xs x (.acquired z t a) r=none := by
  cases t <;> simp [order,orderWith,reachable,real] at p ⊢

theorem exclusive (v k f xs x y h r s i j) (a : order v k f xs x h r=some i)
    (b : order v k f xs y h s=some j) : x.debt.creditor=y.debt.creditor := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,p⟩ := (order_iff _ _ _ _ _ _ _ _).mp a
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,q⟩ := (order_iff _ _ _ _ _ _ _ _).mp b
  exact congrArg (fun z => z.debt.creditor) (sameRight _ _ _ _ _ _ p q).1

theorem sameTerms (v k f xs x y h r s i j) (a : order v k f xs x h r=some i)
    (b : order v k f xs y h s=some j) : x=y ∧ i=j ∧ r.terms=s.terms := by
  obtain ⟨_,_,_,_,_,_,_,m,_,_,_,p⟩ := (order_iff _ _ _ _ _ _ _ _).mp a
  obtain ⟨_,_,_,_,_,_,_,n,_,_,_,q⟩ := (order_iff _ _ _ _ _ _ _ _).mp b
  obtain ⟨rfl,rfl⟩ := sameRight _ _ _ _ _ _ p q
  exact ⟨rfl,rfl,m.trans n.symm⟩

inductive Election where | delivery | value deriving Repr, DecidableEq
inductive Harm where | value | independent deriving Repr, DecidableEq



def compensate (e : Election) (obtained : Bool) (h : Harm) (x : Claim)
    (i : Incident) (t : Moment) (l : Loss) (basis : Bool) :=
  if i.debt==x.debt && i.kind != Breach.forbidden && live ⟨x.debt.debtor,x.thing,t⟩ x && x.high.inside x.low x.due && x.due.through i.event && (h==Harm.independent ||
      (e==Election.value && !obtained)) then consequence i t l basis else none

theorem money (e d h x i t l b w) :
    compensate e d h x i t l b=some w ↔
    i.debt=x.debt ∧ i.kind≠.forbidden ∧ Right ⟨x.debt.debtor,x.thing,t⟩ x ∧ x.high.inside x.low x.due=true ∧ x.due.through i.event=true ∧ (h=.independent ∨ e=.value ∧ d=false) ∧
    Interest i t l ∧ b=true ∧ l.id≠x.debt.key ∧ newDuty i l=w := by
  have guard (q : Bool) (z : Option Bond) : (if q then z else none)=some w ↔ q=true ∧ z=some w := by
    cases q <;> simp
  unfold compensate
  rw [guard]
  simp [cause,live_iff,and_assoc]
  intro q
  simp [q]
theorem noDuplicate (e x i t l b) : compensate e true .value x i t l b=none := by
  simp [compensate]

end Dogma.Redress.Chattel
