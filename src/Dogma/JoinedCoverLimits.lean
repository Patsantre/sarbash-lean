import Dogma.JoinedPayDisposition
import Dogma.EndProtected
import Dogma.CoverageLimit
import Dogma.Plea
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 8500000
namespace Dogma.Joined.Payments.Backstop
open Cession Offset
open Dogma.Personal






def paper (b : Bond) (cap : Nat) : Backing.Paper :=
  {securedId:=b.key,method:=.surety,effective:=true,principalLimit:=some cap}
def position (b : Bond) (n : Nat) : Backing.Debt :=
  ⟨b.key,b.debtor,b.creditor,.contract,n,n,Nat.le_refl _⟩
def relation (b : Bond) (g : Person) : Backing.Relation :=
  ⟨b,.surety,g,b.creditor,b.key,b.deal⟩
def req (b : Bond) (g cap n : Nat) : Backing.Request :=
  ⟨relation b g,position b n,paper b cap⟩
def clean (cap : Nat) : Plea.Defence := ⟨true,true,true,.notExpired,.notExpired,cap⟩
theorem faceValue (b : Bond) (c n : Nat) :
    (paper b c).backing (position b n) =
      (if min c n = 0 then .absent else .accessory .contract (min c n)) ∧
    Backing.available (paper b c) (position b n) = min c n ∧
    Plea.allow (clean c) n 0 = min c n ∧
    Life.Surety.capacity c 0 n = min c n := by
  have h : (paper b c).recognizes (position b n).id (position b n).basis = true := by
    simp [paper,position,Obligations.Security.Instrument.recognizes]
  have e : (paper b c).backing (position b n) =
      (if min c n = 0 then .absent else .accessory .contract (min c n)) := by
    rw [Obligations.Security.Instrument.backing,h]
    simp [paper,position,Option.elim,Nat.min_comm]
  refine ⟨e,?_,?_,rfl⟩
  · rw [Backing.available,e]
    simp only [paper,Backing.earmarked,position,if_true]
    by_cases z : min c n = 0 <;> simp [z,Nat.min_eq_left (Nat.min_le_right c n)]
  · simp [Plea.allow,clean]

theorem linkedCapacity (b : Bond) (g cap n : Nat) (d : b.debtor ≠ b.creditor)
    (j : b.debtor ≠ g) (k : b.creditor ≠ g) (le : n ≤ b.units) :
    Backing.capacity (req b g cap n) = some (min cap n) := by
  apply (Backing.grant ..).mpr
  exact ⟨⟨d,rfl,rfl,rfl,Ne.symm k,fun _ => Ne.symm j⟩,rfl,rfl,rfl,rfl,le,
    (faceValue b cap n).2.1⟩



theorem bothOrders (b : Payments.File) (p : Plan) (y : Conclusion)
    (h : (p,y) ∈ (Payments.evaluate b).decisions) :
    let cap := b.original.security.limit
    let n := y.written
    y.secondPart.balance.openDebt = n ∧
    y.secondPart.balance.secured =
      (match p.toward with
       | .free => min cap n
       | .covered => min (cap-y.setoff.used) n) ∧
    y.preserved ≤ y.secondPart.balance.secured ∧ n ≤ b.original.principal.amount := by
  have a := samePlan b p y h
  have sum := (books b p y h).2.2.2.1
  have le : y.written ≤ b.original.principal.amount := by omega
  refine ⟨?_,?_,?_,le⟩
  all_goals rw [a.1]
  · rfl
  · let f := b.original
    let l := applyAll f (Payments.first f) (early b)
    let z := settle f p l.balance
    let m := applyAll f z.rest (late b)
    have e : l.balance.secured = min f.security.limit l.balance.openDebt :=
      (total f _ (initial b a.2.1) (early b)).2.2.2.1
    have ls : l.balance.Safe := (total f _ (initial b a.2.1) (early b)).2.2.2.2
    have w := safe f a.2.1.1 p l.balance ls
    have zc : z.used + z.rest.openDebt = l.balance.openDebt := w.2.2.2.2.1
    have lateSum : taken m.entries + m.balance.openDebt = z.rest.openDebt :=
      (total f z.rest w.2.2.2.2.2 (late b)).2.2.1
    have final : m.balance.secured = min z.rest.secured m.balance.openDebt :=
      (total f z.rest w.2.2.2.2.2 (late b)).2.2.2.1
    have zq : z.rest.secured = insured p.toward l.balance.openDebt l.balance.secured z.used := rfl
    change m.balance.secured = match p.toward with
      | .free => min f.security.limit m.balance.openDebt
      | .covered => min (f.security.limit-z.used) m.balance.openDebt
    rw [final,zq,e]
    have num (i : Allocation) (c u r l n k : Nat) (one : u+r=l) (two : k+n=r) :
        min (insured i l (min c l) u) n = match i with
          | .free => min c n
          | .covered => min (c-u) n := by cases i <;> simp only [insured] <;> omega
    exact num _ _ _ _ _ _ _ zc lateSum
  · exact (Payments.bound b.original p (result b p).secondPart.balance).1

theorem compatible (b : Payments.File) (p : Plan) (y : Conclusion)
    (h : (p,y) ∈ (Payments.evaluate b).decisions) :
    let c := b.original.security.limit
    let g := b.original.security.provider
    let n := y.written
    let k := y.secondPart.balance.secured
    let orig := b.original.right.acquired.b
    Backing.capacity (req orig g c n) = some (min c n) ∧
    (k = min c n ↔ p.toward = .free ∨ y.setoff.used = 0 ∨ n ≤ c-y.setoff.used) ∧
    (p.toward = .free →
      Cash.Keep b.original.principal.amount c
        (taken y.firstPart.entries+y.setoff.used+taken y.secondPart.entries) k ∧
      Plea.allow (clean c) n 0 = k ∧
      Backing.capacity (req orig g c n) = some k) ∧
    (n=0 → k=0 ∧ y.preserved=0 ∧
      (paper orig c).backing (position orig n) = .absent) := by
  intro c g n k orig
  obtain ⟨_,amt,low,le⟩ := bothOrders b p y h
  have f := (samePlan b p y h).2.1.1
  have sides := b.original.parties f
  have lim := (b.original.face f).2.1
  have pos : 0 < c := f.2.1.2.2.1
  have cap : Backing.capacity (req orig g c n) = some (min c n) :=
    linkedCapacity _ _ _ _ sides.2.1 sides.2.2.1 sides.2.2.2.2.2.1 le
  have sum := (books b p y h).2.2.2.1
  change k = match p.toward with
    | .free => min c n
    | .covered => min (c-y.setoff.used) n at amt
  change y.preserved ≤ k at low
  change _ + n = b.original.principal.amount at sum
  refine ⟨cap,?_,?_,?_⟩
  · cases e : p.toward <;> rw [e] at amt <;> simp at amt ⊢ <;> omega
  · intro free
    rw [free] at amt
    refine ⟨(Cash.Limit.remaining _ _ _ _ lim).mpr ?_,?_,?_⟩
    · rw [← sum,Nat.add_sub_cancel_left]; exact amt
    · exact (faceValue orig c n).2.2.1.trans amt.symm
    · rw [amt];exact cap
  · intro zero
    have z : k = 0 := by rw [amt,zero]; cases p.toward <;> simp
    exact ⟨z,by omega,by rw [(faceValue ..).1,zero];simp⟩

end Dogma.Joined.Payments.Backstop
