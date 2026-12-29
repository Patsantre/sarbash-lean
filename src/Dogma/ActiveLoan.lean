import Dogma.LoanRegister
import Dogma.Distinct



set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.Active

def owed (r : Report) :=
  (r.duty.need.signed && !r.seen.signed) ||
  (r.duty.need.original && r.delivered.isNone) ||
  (r.duty.need.lossMark && !r.seen.lossMark)

def Owed (r : Report) :=
  (r.duty.need.signed=true ∧ r.seen.signed=false) ∨
  (r.duty.need.original=true ∧ r.delivered=none) ∨
  (r.duty.need.lossMark=true ∧ r.seen.lossMark=false)

theorem owed_iff (r) : owed r=true ↔ Owed r := by
  cases k : r.delivered <;> simp [owed,Owed,k,or_assoc]

def paperIDs (rs : List Report) := rs.bind fun r => r.mentioned.toList

structure Status where
  original : Bond
  left : Nat
  confirm : Bool
  deriving Repr, DecidableEq

def remaining (s : Status) : Option Bond :=
  if 0<s.left then some {s.original with units:=s.left} else none

def reciprocalNow (v : Reading) (s : Status) :=
  (remaining s).isSome && v==.allDuties && s.confirm

def readAt (f : File) (es : List Entry) : Option Status := do
  let b ← atIssue f.part f.deal f.cut
  let rs ← run f [] es
  if Many.distinct (paperIDs rs) then
    some ⟨b,(balance b f.cut (es.map Entry.paid)).openAmount,rs.any owed⟩
  else none

def Explained (f : File) (es : List Entry) (s : Status) :=
  Origin f.part f.deal f.cut s.original ∧
  (∃ n, Received s.original f.cut (es.map Entry.paid) n ∧ s.left=s.original.units-n) ∧
  ∃ rs, Course f [] es rs ∧ Many.Distinct (paperIDs rs) ∧
    (s.confirm=true ↔ ∃ r ∈ rs, Owed r)

theorem answer_iff (f es s) :
    readAt f es=some s ↔ Explained f es s := by
  simp only [Explained,←origin_iff,←Dogma.received_iff,←owed_iff,←List.any_eq_true,
    ←Bool.eq_iff_iff,←Many.distinct_iff]
  have c (rs) : Course f [] es rs ↔ run f [] es=some rs := by simp [run_iff]
  cases s with
  | mk b n a =>
    cases g : atIssue f.part f.deal f.cut <;> cases h : run f [] es <;>
      simp [readAt,g,h,c,bind,Option.bind,balance,settle]
    constructor
    · rintro ⟨x,rfl,rfl,rfl⟩;exact ⟨rfl,rfl,x,rfl⟩
    rintro ⟨rfl,rfl,x,rfl⟩;exact ⟨x,rfl,rfl,rfl⟩

theorem bilateral_iff (v s) :
    reciprocalNow v s=true ↔ 0<s.left ∧ v=.allDuties ∧ s.confirm=true := by
  by_cases h : 0<s.left <;> simp [reciprocalNow,remaining,h]

theorem debt_iff (f es s b) (h : readAt f es=some s) :
    remaining s=some b ↔ ∃ n,
      Received s.original f.cut (es.map Entry.paid) n ∧ n<s.original.units ∧
      b={s.original with units:=s.original.units-n} := by
  obtain ⟨_,⟨n,z,t⟩,_⟩ := (answer_iff ..).mp h
  rw [←Dogma.received_iff] at z
  simp only [remaining,t,←Dogma.received_iff,z]
  by_cases e : n<s.original.units
  · have a : 0<s.original.units-n := by omega
    simp [a,e]
    exact eq_comm
  · have a : ¬0<s.original.units-n := by omega
    simp [a,e]

theorem right {f es s} (h : readAt f es=some s) :
    s.original.answer = ⟨f.deal.issue.what.giver,f.deal.issue.what.recipient,
        .doAct,f.deal.issue.what.object,f.deal.issue.what.units⟩ ∧
      s.original.debtor ≠ s.original.creditor ∧ 0 < s.original.units :=
  principal _ _ _ _ ((origin_iff ..).mpr ((answer_iff ..).mp h).1)

end Dogma.Bilateral.History.Papers.Active
