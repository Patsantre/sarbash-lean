import Dogma.AllPayersRelease


set_option autoImplicit false
namespace Dogma.Plural.Passive.Collection.Competing

def endOfDebt (b : Debt) (t : Moment) (es : List Step) (k p : Person) :=
  if external b.file p k then (get b t es).map (fun z => z.due==0) else none

theorem actual (b t es k p) :
    endOfDebt b t es k p=some true ↔
    Valid b t es ∧ k∈b.file.group.holders.ids ∧ p∈b.file.group.payers.ids ∧
      Released b t es k p := by
  have w : endOfDebt b t es k p=some true ↔
      Valid b t es ∧ k∈b.file.group.holders.ids ∧ p∈b.file.group.payers.ids ∧
      b.file.face≤received b (Trace.snapshot es b.file.deal t) := by
    cases e : external b.file p k <;> cases h : admissible b t es <;>
      simp [endOfDebt,get,e,h,←admitted,(never_more ..).2,Nat.sub_eq_zero_iff_le]
    · intro u v
      have eq := (endpoints ..).mpr ⟨v,u⟩
      rw [e] at eq
      contradiction
    · obtain ⟨m,n⟩ := (endpoints ..).mp e
      simp [m,n]
  rw [w]
  exact ⟨fun ⟨a,u,v,h⟩ => ⟨a,u,v,(paidOff a u v).mpr h⟩,
    fun ⟨a,u,v,h⟩ => ⟨a,u,v,(paidOff a u v).mp h⟩⟩



def separate (b : Debt) (p : Person) (es : List Step) :=
  b.file.face-received b (es.filter fun e => (event b e).map Prod.fst==some p)

theorem fault {b e g p q} (a : Posted b e p b.file.face)
    (c : Posted b g q b.file.face) (d : p≠q) :
    (process b (start b) [e]).due=0 ∧ separate b q [e]=b.file.face ∧
    0<separate b q [e] ∧
    (process b (start b) [e,g]).excess=b.file.face ∧
    received b [e,g]=b.file.face+b.file.face := by
  have pos := a.2.2.2.2
  simp [process,start,applyOne,credit,separate,received,paid,
    (event_iff ..).mpr a,(event_iff ..).mpr c,d,pos]

open Trials (moneyIn flat)
open Tests (vehicle goods cut)
theorem twice :
    endOfDebt flat cut [moneyIn 1 10 100] 20 11=some true ∧
    separate flat 11 [moneyIn 1 10 100]=100 ∧
    endOfDebt flat cut [moneyIn 1 10 99] 20 11=some false ∧
    endOfDebt flat cut [moneyIn 1 10 100] 21 11=none ∧
    endOfDebt flat cut [moneyIn 1 10 100] 20 15=none ∧
    endOfDebt (vehicle 100) cut [goods 99] 20 10=none ∧
    Tests.leftEach [moneyIn 1 10 100,moneyIn 2 11 100]=some (0,100,some false,some false) := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Passive.Collection.Competing
