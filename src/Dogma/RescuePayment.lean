import Dogma.Rescue
import Dogma.Performance
set_option autoImplicit false
namespace Dogma.Rescue




structure Accounts where
  bonus : Bond
  care : Bond
  paidBonus : Account
  paidCare : Account
  deriving Repr, DecidableEq

def events (d : File) (xs : List (Item Delivery)) := Trace.snapshot xs d.deal d.cutoff
def after (d : File) (xs : List (Item Delivery)) (t : Moment) :=
  (events d xs).filter (fun e => t.earlier e.time)
def separate (d : File) (a b : Bond) (xs : List (Item Delivery)) :=
  a.key != b.key && Trace.ordered (events d xs) &&
    (events d xs).all (fun e => e.uid != a.key && e.uid != b.key)
def calculate (d : File) (xs : List (Item Delivery)) : Option Accounts := do
  let a ← reward d
  let b ← expenses d
  let f ← d.discovered
  let r ← d.back
  if separate d a b xs && f.thing==r.animal && f.found.earlier r.returned then
    some ⟨a,b,balance a d.cutoff (after d xs f.found),balance b d.cutoff (after d xs r.returned)⟩
  else none

def Charge (d : File) (xs : List (Item Delivery)) (b : Bond) (t : Moment) (a : Account) :=
  ∃ n, Received b d.cutoff (after d xs t) n ∧ Balances b.units n a

theorem fromBoth (d xs u) : calculate d xs=some u ↔
    Earned d u.bonus ∧ Costs d u.care ∧
    u.bonus.key≠u.care.key ∧ Trace.Admissible (events d xs) ∧
    (∀ e ∈ events d xs, e.uid≠u.bonus.key ∧ e.uid≠u.care.key) ∧
    ∃ f r, d.discovered=some f ∧ d.back=some r ∧ f.thing=r.animal ∧
      f.found.earlier r.returned=true ∧ Charge d xs u.bonus f.found u.paidBonus ∧
      Charge d xs u.care r.returned u.paidCare := by
  have q (b t a) : Charge d xs b t a ↔ balance b d.cutoff (after d xs t)=a :=
    (balance_iff ..).symm
  simp only [←reward_iff,←costs_iff,q]
  constructor
  · intro h
    cases a : reward d with
    | none => simp [calculate,a] at h
    | some b =>
      cases k : expenses d with
      | none => simp [calculate,k,a] at h
      | some c =>
        cases g : d.discovered with
        | none => simp [calculate,k,g,a] at h
        | some f =>
          cases p : d.back with
          | none => simp [calculate,k,g,p,a] at h
          | some r =>
            simp only [calculate,k,g,p,a,bind,Option.bind] at h
            split at h
            · rename_i good
              simp [separate,Trace.ordered_iff,List.all_eq_true,and_assoc] at good
              cases h
              exact ⟨rfl,rfl,good.1,good.2.1,good.2.2.1,f,r,rfl,rfl,good.2.2.2.1,good.2.2.2.2,rfl,rfl⟩
            contradiction
  rintro ⟨a,b,i,t,k,f,r,g,p,j,e,u1,u2⟩
  simp [calculate,a,b,g,p,bind,Option.bind,separate,i,Trace.ordered_iff,t,
    List.all_eq_true,k,j,e,u1,u2]
  exact k

theorem oneUse (d xs u) (h : calculate d xs=some u) (a b : Item Delivery)
    (x : a ∈ events d xs) (y : b ∈ events d xs)
    (p : u.bonus.direct a=true) (q : u.care.direct b=true) : a.uid≠b.uid := by
  obtain ⟨_,_,i,t,_⟩ := (fromBoth ..).mp h
  intro eq
  have s := Trace.unique_id t x y eq
  subst b
  exact i (((direct_iff ..).mp p).2.1.symm.trans ((direct_iff ..).mp q).2.1)

def amounts (d : File) (xs : List (Item Delivery)) :=
  (calculate d xs).map (fun x => (x.paidBonus.openAmount,x.paidCare.openAmount))
def unit (id kind toWho : Nat) (t : Moment := ⟨6,2⟩) : Item Delivery :=
  ⟨id,7,t,⟨kind,20,toWho,.money 1,8⟩⟩
def ambiguous :=
  {common 10 with support:=(common 10).support.map fun (e : Item Care) => {e with uid:=1}}
def sample := unit 3 2 10
theorem oneReceipt :
    amounts (common 10) []=some (30,8) ∧
    amounts (common 10) [sample]=some (30,0) ∧
    amounts (common 10) [unit 3 1 10]=some (22,8) ∧
    amounts (common 10) [unit 3 9 10]=some (30,8) ∧
    amounts (common 10) [unit 3 1 10 ⟨4,1⟩,sample]=none ∧
    amounts (common 10) [unit 4 1 10 ⟨4,1⟩,sample]=some (22,0) ∧
    amounts (common 10) [unit 4 1 10 ⟨3,1⟩,sample]=some (30,0) ∧
    amounts (common 10) [unit 3 2 10 ⟨6,1⟩]=some (30,8) ∧
    amounts (common 10) [unit 3 2 11]=some (30,8) ∧
    amounts different [sample]=some (30,8) ∧
    amounts different [unit 3 2 11]=some (30,0) ∧
    amounts ambiguous [unit 3 1 10]=none ∧
    amounts {common 10 with announced:=none} [unit 3 1 10]=none ∧
    amounts {common 10 with back:=none} [sample]=none ∧
    amounts (common 10) [sample,sample]=none ∧
    amounts (common 10) [unit 1 2 10]=none ∧
    amounts (common 10) [sample,{sample with deal:=8}]=some (30,0) := by
  repeat' first | apply And.intro | rfl
end Dogma.Rescue
