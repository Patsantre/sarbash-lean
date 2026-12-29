import Dogma.ActiveFraction
import Dogma.ActiveLetters
import Dogma.AllPayersRelease
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace Dogma.Plural.External
open Active JointDuty




structure Case where
  atDebt : FileAt
  owners : Option Agreement := none
  scale : Nat := 1
  deriving Repr, DecidableEq

def group (c : Case) := c.atDebt.debt
def file (c : Case) := (group c).file
def joint (c : Case) (s : SideKind) := determined (file c) s (reasonsFor (group c) s)
def fromAll (c : Case) := joint c .payers
def toAll (c : Case) := joint c .holders
def about (c : Case) (d k : Person) := external (file c) d k



def amountOf (c : Case) (d k : Person) : Option Ratio :=
  if !about c d k then none
  else if fromAll c then
    quota (file c) .holders (reasonsFor (group c) .holders) c.owners k
  else exactCeiling (group c) d k

def Right (c : Case) (d k : Person) (q : Ratio) :=
  d∈(file c).group.payers.ids ∧ k∈(file c).group.holders.ids ∧
    ((fromAll c=true ∧ Quota (file c) .holders (reasonsFor (group c) .holders) c.owners k q) ∨
     (fromAll c=false ∧ toAll c=true ∧
       Quota (file c) .payers (reasonsFor (group c) .payers) (group c).terms d q))

theorem exact (c d k q) : amountOf c d k=some q ↔ Right c d k q := by
  have a : active (group c)=toAll c := rfl
  simp only [Right,←and_assoc,←endpoints]
  change _ ↔ about c d k=true ∧ _
  by_cases h : about c d k=true
  · obtain ⟨m,n⟩ := (endpoints ..).mp h
    change d∈(group c).file.group.payers.ids at m
    change k∈(group c).file.group.holders.ids at n
    cases u : fromAll c <;> simp [amountOf,h,u,Active.assigned,a,quota_iff,m,n] <;> intro _ <;> exact Iff.rfl
  · simp [amountOf,h]

theorem fullJoint (c d k) (p : fromAll c=true) (h : toAll c=true)
    (m : about c d k=true) :
    amountOf c d k=some ⟨(file c).face,1⟩ := by
  obtain ⟨a,b⟩ := (endpoints ..).mp m
  exact (exact ..).mpr ⟨a,b,.inl ⟨p,((determined_iff ..).mp h).1,b,.inl ⟨h,rfl⟩⟩⟩

theorem positive (c d k q) (h : amountOf c d k=some q) : 0<q.count := by
  obtain ⟨_,_,⟨_,r⟩|⟨_,_,r⟩⟩ := (exact ..).mp h
  all_goals exact positiveUnit _ _ _ _ _ _ ((quota_iff ..).mpr r)

def ticks (c : Case) (d k : Person) :=
  (amountOf c d k).bind fun q => (Scale.mk c.scale q.count).exact q.total

theorem measured (c d k n) :
    ticks c d k=some n ↔ ∃ q,Right c d k q ∧ n*q.count=q.total*c.scale := by
  simp only [ticks,Option.bind_eq_some,Scale.exact_iff,←exact]
  apply exists_congr; intro q
  apply and_congr_right;intro h
  simp [positive _ _ _ _ h]

theorem allOrEach (c d k n) (p : fromAll c=true) (h : toAll c=true) (m : about c d k=true) :
    ticks c d k=some n ↔ n=(file c).face*c.scale := by
  simp [ticks,fullJoint _ _ _ p h m,Scale.exact_iff]

theorem samePayers (c d e k) (p : fromAll c=true)
    (m : about c d k=true) (o : about c e k=true) :
    amountOf c d k=amountOf c e k ∧ ticks c d k=ticks c e k := by
  simp [ticks,amountOf,m,o,p]

theorem sameHolders (c d k j) (h : toAll c=true)
    (m : about c d k=true) (o : about c d j=true) :
    amountOf c d k=amountOf c d j ∧ ticks c d k=ticks c d j := by
  cases p : fromAll c
  · have ac : active (group c)=true := h
    change external (group c).file d k=true at m
    change external (group c).file d j=true at o
    simp [ticks,amountOf,p,about,file,exactCeiling,m,o,ac]
  · simp [ticks,fullJoint c _ _ p h m,fullJoint c _ _ p h o]

theorem bothSeveral (c d k) (hp : fromAll c=false) (hc : toAll c=false) :
    amountOf c d k=none := by
  have a : active (group c)=false := hc
  simp [amountOf,hp,exactCeiling,a]

end Dogma.Plural.External
