import Dogma.NamedRows
import Dogma.Shares
import Dogma.Presence



set_option autoImplicit false
namespace Dogma.Plural

inductive Scope where
  | proceeds
  | rights (oppositeConsents : Bool)
  | law | regulation
  deriving Repr, DecidableEq

structure Agreement where
  key : Key
  deal : Deal
  side : SideKind
  contents : Table
  scope : Scope
  established : Bool
  deriving Repr, DecidableEq

inductive Reading where | externalBasis | rightHolders
  deriving Repr, DecidableEq

def extendsTo (v : Reading) (s : SideKind) : Scope → Bool
  | .proceeds => false
  | .rights party => party || (v == .rightHolders && s == .holders)
  | .law | .regulation => true

def counts (v : Reading) (f : File) (s : SideKind) (a : Agreement) :=
  a.key == f.key && a.deal == f.deal && a.side == s && a.established && extendsTo v s a.scope

theorem counts_iff (v : Reading) (f : File) (s : SideKind) (a : Agreement) :
    counts v f s a = true ↔ a.key = f.key ∧ a.deal = f.deal ∧ a.side = s ∧ a.established = true ∧
      (a.scope = .law ∨ a.scope = .regulation ∨ a.scope = .rights true ∨
        (a.scope = .rights false ∧ v = .rightHolders ∧ s = .holders)) := by
  unfold counts
  cases h : a.scope with
  | rights b => cases b <;> simp [extendsTo,and_assoc]
  | _ => simp [extendsTo,and_assoc]

def terms (v : Reading) (f : File) (s : SideKind) (extra : Option Agreement) :=


  extra.bind (fun a => if counts v f s a then
    some ((Named.arrange (f.side s).ids a.contents).getD []) else none)

theorem private_only (f : File) (v : Reading) (s : SideKind) (a : Agreement)
    (u : a.scope = .proceeds) : terms v f s (some a) = none := by
  simp [terms,Option.bind,counts,u,extendsTo]

def due (v : Reading) (f : File) (s : SideKind) (p : Person) (extra : Option Agreement) :=
  amount f s (terms v f s extra) p

theorem right_iff (v : Reading) (f : File) (s : SideKind) (p : Person)
    (a : Option Agreement) (n : Nat) :
    due v f s p a = some n ↔ ∃ xs, Agrees f s (terms v f s a) xs ∧ (p,n) ∈ xs :=
  amount_iff _ _ _ _ _

theorem brokenList (v f s a) (h : counts v f s a=true)
    (k : Named.arrange (f.side s).ids a.contents=none) (p) : due v f s p (some a)=none := by
  cases e : due v f s p (some a) with
  | none => rfl
  | some n =>
    obtain ⟨xs,⟨d,w⟩,_⟩ := (right_iff ..).mp e
    simp [terms,h,k] at w
    have l := d.2.1
    simp [←w,Parties.Side.ids] at l

theorem sameDues (v : Reading) (f : File) (s : SideKind) (a : Agreement) (p : Person) (xs : Table) (hk : Many.Distinct (a.contents.map Prod.fst))
    (hn : Many.Distinct (xs.map Prod.fst)) (rows : ∀ x, x ∈ a.contents ↔ x ∈ xs) :
    due v f s p (some a)=due v f s p (some {a with contents:=xs}) := by
  have h := Named.unchanged (f.side s).ids a.contents xs hk hn rows
  simp [due,terms,counts,h]

namespace Farm

def split (scope : Scope) : Agreement := ⟨7,17,.holders,[(20,30),(21,70)],scope,true⟩
def tenant (scope : Scope) : Agreement := ⟨7,17,.payers,[(10,70),(11,30)],scope,true⟩

def canReceive (t : Moment) (agent : Option Deposit.Agent) :=
  agent.any (fun a => a.paper.who == 21 && Deposit.current (tractor.route 10 20) t a)

theorem mandate_iff (t : Moment) (agent : Option Deposit.Agent) :
    canReceive t agent = true ↔
      ∃ a, agent = some a ∧ a.paper.who = 21 ∧ Deposit.Existing (tractor.route 10 20) t a := by
  cases agent <;> simp [canReceive,Option.any,Deposit.current_iff]

inductive Collection where | individual | everyone
  deriving Repr, DecidableEq

structure Figures where
  own : Nat
  allowed : Nat
  credited : Nat
  unassigned : Nat
  totalDue : Nat
  deriving Repr, DecidableEq



def statement (v : Reading) (c : Collection) (a : Option Agreement)
    (agent : Option Deposit.Agent) (e : Item Delivery) := do
  if !(tractor.route 10 21).direct e then none else
    let son ← due v tractor .holders 21 a
    let father ← due v tractor .holders 20 a
    let allowed := if canReceive e.time agent then son + father
      else if c == Collection.everyone then 0 else son
    let ledger := settle allowed e.what.units
    some (Figures.mk son allowed ledger.credited ledger.extra (tractor.face - ledger.credited))

theorem two_parts (v : Reading) (a : Option Agreement) (x y : Nat)
    (one : due v tractor .holders 21 a = some x)
    (two : due v tractor .holders 20 a = some y) : x + y = 100 := by
  unfold due amount at one two
  obtain ⟨xs,s,m⟩ := Option.bind_eq_some.mp one
  obtain ⟨ys,u,n⟩ := Option.bind_eq_some.mp two
  have same := Option.some.inj (s.symm.trans u)
  subst ys
  have ok := ((allocation_iff ..).mp s).1
  have w : xs.map Prod.fst = [20,21] := ok.2.1
  have k : sum xs = 100 := ok.2.2
  match xs with
  | [(i,z),(j,l)] =>
    simp at w
    obtain ⟨rfl,rfl⟩ := w
    simp [find,sum] at k m n
    omega
  | [] | [_] | _::_::_::_ => simp at w

theorem statement_iff (v : Reading) (c : Collection) (a : Option Agreement)
    (agent : Option Deposit.Agent) (e : Item Delivery) (r : Figures) :
    statement v c a agent e = some r ↔
      Qualifies (tractor.route 10 21) e ∧ due v tractor .holders 21 a = some r.own ∧
      (∃ y, due v tractor .holders 20 a = some y ∧
        r.allowed = (if canReceive e.time agent then r.own+y else if c == Collection.everyone then 0 else r.own)) ∧
      r.credited = min r.allowed e.what.units ∧ r.unassigned = e.what.units - r.allowed ∧
      r.totalDue = tractor.face - r.credited := by
  cases r
  simp only [statement,← direct_iff]
  cases (tractor.route 10 21).direct e <;> cases due v tractor .holders 21 a <;>
    cases due v tractor .holders 20 a <;> simp [bind,Option.bind,settle]
  rintro rfl
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl,rfl⟩

end Farm
end Dogma.Plural
