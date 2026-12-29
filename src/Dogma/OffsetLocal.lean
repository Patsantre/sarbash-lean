import Dogma.AssignmentGround
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Dogma.Offset.LocalKey




structure Index where
  left : Key
  leftDeal : Deal
  right : Key
  rightDeal : Deal
  deriving DecidableEq,Repr

def different (i : Index) := i.left != i.right || i.leftDeal != i.rightDeal

theorem distinct (i : Index) : different i=true ↔
    (i.leftDeal,i.left)≠(i.rightDeal,i.right) := by
  by_cases h : i.leftDeal=i.rightDeal <;> simp [different,h]

def exchange (a b n : Key) := if n=a then b else if n=b then a else n
theorem involution (a b n) : exchange a b (exchange a b n)=n := by
  by_cases h : n=a
  · by_cases k : b=a <;> simp [exchange,h,k]
  · by_cases k : n=b <;> simp_all [exchange]

def key (i : Index) (n : Key) :=
  if i.left=i.right then exchange i.left (i.left+1) n else n

theorem twice (i n) : key i (key i n)=n := by
  by_cases h : i.left=i.right <;> simp [key,h,involution]

theorem same (i a b) : key i a=key i b ↔ a=b :=
  ⟨fun h => by simpa only [twice] using congrArg (key i) h,congrArg (key i)⟩

theorem apart (i : Index) : key i i.right≠i.left := by
  by_cases h : i.left=i.right
  · simp [key,h,exchange,Nat.succ_ne_self]
  · simp [key,h,Ne.symm h]

def rename (i : Index) (b : Bond) : Bond := {b with key:=key i b.key}

theorem again (i b) : rename i (rename i b)=b := by simp [rename,twice]

theorem unique (i a b) : rename i a=rename i b ↔ a=b :=
  ⟨fun h => by simpa only [again] using congrArg (rename i) h,congrArg (rename i)⟩




def adjust (i : Index) (t : Veto.Terms) : Veto.Terms :=
  {t with onClaim:=t.onClaim.map fun a =>
    if a=i.left then i.left else if a=i.right then key i i.right
    else i.left+key i i.right+1}

theorem applies (i t) :
    ((adjust i t).onClaim=none ∨ (adjust i t).onClaim=some (key i i.right) ∨
       (adjust i t).onClaim=some i.left) ↔
    (t.onClaim=none ∨ t.onClaim=some i.right ∨ t.onClaim=some i.left) := by
  cases h : t.onClaim with
  | none => simp [adjust,h]
  | some n =>
    by_cases a : n=i.left
    · simp [adjust,h,a]
    by_cases b : n=i.right
    · simp [adjust,h,a,b,Ne.symm (show i.left≠i.right from fun l => a (b.trans l.symm))]
    have c (j k : Nat) : j+k+1≠j ∧ j+k+1≠k := by omega
    have g := c i.left (key i i.right)
    simp [adjust,h,a,b,g.1,g.2]

def sign (i : Index) (n : Item Statement) : Item Statement :=
  {n with what:={n.what with active:=key i n.what.active}}

theorem exact (i n) : sign i (sign i n)=n := by simp [sign,twice]

theorem protect (i : Index) (n : Item Statement) (t) (a : n.what.active=i.right) (b : n.what.passive=i.left) :
    Veto.covers (adjust i t) (sign i n).what=Veto.covers t n.what := by
  apply Bool.eq_iff_iff.mpr
  simp only [Veto.covers_iff,sign,a,b,applies]
  rfl

structure Document where
  n : Item Statement

  other : Option Deal
  deriving Repr,DecidableEq

inductive Fault where
  | duplicate | missing | wrong
  deriving Repr,DecidableEq

def identify (i : Index) (q : Document) : Except Fault (Item Statement) :=
  if !different i then .error .duplicate
  else if q.other=none then .error .missing
  else if q.n.deal=i.leftDeal ∧ q.n.what.passive=i.left ∧ q.n.what.active=i.right ∧
      q.other=some i.rightDeal then .ok (sign i q.n)
  else .error .wrong

def Identifies (i : Index) (q : Document) :=
  (i.leftDeal,i.left)≠(i.rightDeal,i.right) ∧ q.n.deal=i.leftDeal ∧
    q.n.what.passive=i.left ∧ q.n.what.active=i.right ∧
    q.other=some i.rightDeal

theorem identified (i q n) : identify i q=.ok n ↔ Identifies i q ∧ sign i q.n=n := by
  simp only [identify,Identifies,←distinct]
  cases h : different i <;> cases q.other <;> simp [h,and_assoc]
  all_goals split <;> simp_all [and_assoc]

theorem uniquePair (i j q a b) (g : identify i q=.ok a) (e : identify j q=.ok b) : i=j := by
  obtain ⟨⟨_,u,v,w,s⟩,_⟩ := (identified ..).mp g
  obtain ⟨⟨_,x,y,z,r⟩,_⟩ := (identified ..).mp e
  have l := Option.some.inj (s.symm.trans r)
  cases i; cases j; simp_all

end Dogma.Offset.LocalKey
