import Dogma.Plea
import Dogma.OffsetRoles
set_option autoImplicit false
namespace Dogma.Personal.Stop
open Secondary.Means (could SetOff Reading access)
open Offset (Pair)
inductive FilePolicy where | mayFile | obstacle
  deriving DecidableEq, Repr
structure Account where
  debt : Nat
  availableReverse : Nat
  withheld : Nat
  mayClaim : Bool
  deriving Repr, DecidableEq

def quote (v : Reading) (w : FilePolicy) (d c : Nat) :=
  Account.mk d c (d-access v d c) (decide (0<d) && (decide (w=.mayFile) || c==0))
def reduce (d c posted : Nat) :=
  if posted≤min d c then some (d-posted,c-posted) else none
def coveredPair (p : Pair) (a : Secondary.Relation) (t : Moment) :=
  p.active.b==a.debt && p.passive.b.key != a.debt.key &&
  Offset.reciprocal a.debt p.passive.b && p.delegated.isNone &&
  distinct a.debt.debtor a.debt.creditor a.additional && a.effective &&
  a.opened.through t && decide (0<a.debt.units ∧ 0<a.bound) &&
  (a.basis==.security false || a.basis==.security true)




inductive Attribution where | balance | covered deriving DecidableEq, Repr
def sized (scope : Attribution) (v : Reading) (w : FilePolicy) (cap d c : Nat) :=
  let protectedPart := min cap d
  let collect := match scope with
    | .balance => min cap (access v d c)
    | .covered => access v protectedPart c
  {quote v w d c with withheld:=protectedPart-collect,mayClaim:=decide (0<cap) && (quote v w d c).mayClaim}

theorem bounded (s v w b d c) :
    (sized s v w b d c).withheld≤min b d ∧ (sized s v w b d c).debt=d := by
  simp only [sized,quote]
  exact ⟨Nat.sub_le _ _,trivial⟩
theorem beforeCap (v w b d c) :
    (sized .balance v w b d c).withheld + min b (access v d c)=min b d := by
  cases v <;> simp [sized,access] <;> (repeat' split) <;> omega
theorem fullCase (s v w b d c) (h : d≤b) (pos : 0<b) :
    sized s v w b d c=quote v w d c := by
  cases s <;> cases v <;> simp [sized,access,quote,pos] <;> (repeat' split) <;> omega

def compute (v : Reading) (w : FilePolicy) (p : Pair) (a : Secondary.Relation) (t : Moment)
    (posted : Nat) :=
  let n := if could a {} p t then p.passive.b.units else 0
  if coveredPair p a t then
    (reduce a.debt.units n posted).map (fun q => sized .balance v w a.bound q.1 q.2)
  else none
def picture (v : Reading) (w : FilePolicy) (p : Pair) (a : Secondary.Relation) (t : Moment)
    (posted : Nat) := (compute v w p a t posted).map (fun r => (r,p.passive.b.units-posted))
theorem stopped (v : Reading) (w : FilePolicy) (p : Pair) (a : Secondary.Relation) (t : Moment)
    (valid : coveredPair p a t=true) (h : could a {} p t=false) :
    picture v w p a t 0=some (sized .balance v w a.bound a.debt.units 0,p.passive.b.units) := by
  simp [picture,compute,reduce,h,valid]
theorem posted_iff (d c x r s : Nat) :
    reduce d c x=some (r,s) ↔ r+x=d ∧ s+x=c := by
  simp [reduce];omega

theorem payment (v : Reading) (w : FilePolicy) (p : Pair) (a : Secondary.Relation) (t : Moment)
    (x : Nat) (active : 0<x) (z : Account) :
    compute v w p a t x=some z ↔ coveredPair p a t=true ∧ SetOff a {} p t ∧
      x≤a.debt.units ∧ x≤p.passive.b.units ∧
      sized .balance v w a.bound (a.debt.units-x) (p.passive.b.units-x)=z := by
  rw [← Secondary.Means.could_iff]
  cases k : coveredPair p a t <;> cases h : could a {} p t <;> simp [compute,k,h,reduce,Nat.le_min,Ne.symm (Nat.ne_of_gt active),Nat.ne_of_gt active]
  constructor
  · rintro ⟨u,⟨⟨h1,h2⟩,rfl⟩,g⟩; exact ⟨h1,h2,g⟩
  · rintro ⟨h1,h2,g⟩;exact ⟨_,⟨⟨h1,h2⟩,rfl⟩,g⟩

theorem temporary (v : Reading) (w : FilePolicy) (d c : Nat) :
    (quote v w d c).debt=d ∧ (quote v w d c).availableReverse=c ∧
    (quote v w d c).withheld + access v d c=d := by
  cases v <;> simp [quote,access] <;> (repeat' split) <;> omega
theorem full (v : Reading) (w : FilePolicy) (n : Nat) (pos : 0<n) :
    (quote v w n n).withheld=n ∧
    ((quote v w n n).mayClaim=true ↔ w=.mayFile) := by
  cases v <;> simp [quote,access,pos,Nat.ne_of_gt pos]
theorem consumed (v : Reading) (w : FilePolicy) (d c : Nat) (h : c ≤ d) :
    reduce d c c=some (d-c,0) ∧ (quote v w (d-c) 0).withheld=0 := by
  cases v <;> simp [posted_iff,quote,access,h] <;> (repeat' split) <;> omega

def missed (toK fromK toP : Nat) := (toK-fromK,fromK-toP,toK-toP)
theorem circle (paid sent received : Nat) (a : sent≤paid) (b : received≤sent) :
    (missed paid sent received).1+(missed paid sent received).2.1=
      (missed paid sent received).2.2 ∧
    ((missed paid sent received).2.2=0 ↔ paid=sent ∧ sent=received) := by
  simp [missed];omega

def date : Moment := ⟨10,1⟩
def claims (n : Nat) (veto : Bool) : Pair :=
  let m : Offset.Claim := {b:=loan 7 100,term:=.on date}
  let rev : Offset.Claim := {b:={loan 8 n with debtor:=1,creditor:=0},term:=.on date,bars:=if veto then [.agreement] else []}
  ⟨rev,m,⟨11,11,date,⟨1,0,7,8,n,none⟩⟩,none⟩
def across (p : Pair) : Pair := ⟨p.active,p.passive,⟨12,11,date,⟨0,1,8,7,100,none⟩⟩,none⟩
def party (p : Pair) : Secondary.Relation :=
  ⟨p.active.b,2,p.active.b.units,⟨1,1⟩,.security false,true⟩

def test (r : Reading) (v : FilePolicy) (n : Nat) (b : Bool) (x : Nat) :=
  compute r v (claims n b) (party (claims n b)) date x
theorem cases :
    picture .uncovered .obstacle (claims 100 true) (party (claims 100 true)) date 0=some (⟨100,0,0,true⟩,100) ∧
    could (party (claims 30 false)) {} (claims 30 false) date=true ∧
    could (party (across (claims 30 false))) {} (across (claims 30 false)) date=true ∧
    could (party (claims 30 false)) {} (claims 30 false) ⟨10,0⟩=false ∧
    test .uncovered .mayFile 100 false 0=some ⟨100,100,100,true⟩ ∧
    test .uncovered .obstacle 100 false 0=some ⟨100,100,100,false⟩ ∧
    test .uncovered .obstacle 100 true 0=some ⟨100,0,0,true⟩ ∧
    test .uncovered .obstacle 100 true 30=none ∧
    test .uncovered .mayFile 30 false 0=some ⟨100,30,30,true⟩ ∧
    test .complete .mayFile 30 false 0=some ⟨100,30,0,true⟩ ∧
    test .exhaust .mayFile 30 false 0=some ⟨100,30,100,true⟩ ∧
    test .uncovered .mayFile 30 false 30=some ⟨70,0,0,true⟩ ∧
    missed 100 100 100=(0,0,0) ∧ missed 100 60 40=(40,20,60) := by decide
end Dogma.Personal.Stop
