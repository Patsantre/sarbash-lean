import Dogma.RefusalPast




set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Past
open Receipt Later Redress Redress.Cooperate ByPosition

def inspect (u : Relation) (v : When) (i : Input) : Option Book := do
  let x ← Copies.audit u i.ledger
  if i.offer.all (fun o => retained i.ledger x o || Denials.second v i x o)
    then some x else none

def Course (u : Relation) (v : When) (i : Input) (x : Book) :=
  Copies.RecordedAt u i.ledger x ∧
  ∀ o, i.offer=some o → Unspent i.ledger x o ∨ Denials.Separate v i x o

theorem inspect_iff (u v i x) : inspect u v i=some x ↔ Course u v i x := by
  simp only [inspect,Course,bind,Option.bind_eq_some,Defects.if_result,Option.some.injEq,
    Copies.audit_iff]
  cases i.offer <;> simp [Option.all,retained_iff,Denials.second_iff]

theorem extended (v i x) : Denials.inspect v i=some x ↔
    Course .earlier v i x ∧ Many.Distinct (references i.ledger x.base) := by
  have h : Ordered.Tracked i.ledger x ↔
      Copies.RecordedAt .earlier i.ledger x ∧ Many.Distinct (references i.ledger x.base) := by
    rw [←Ordered.check_iff]
    exact Copies.changed .earlier i.ledger x
  rw [Denials.inspect_iff]
  simp only [Denials.Course,Course,h,and_assoc,and_left_comm,and_comm]



def history (w : Sequence) (v : When) (i : Input) (x : Book) := do
  let p ← i.prior
  if p.denial.act=Receipt.Action.issue then some (standingAt w v i.ledger x p) else none

def screened (w : Sequence) (v : When) (i : Input) (x : Book) : Input :=
  {i with prior:=i.prior.filter (fun p => p.denial.act != .issue || standingAt w v i.ledger x p)}

def read (u : Relation) (w : Sequence) (clock : Window) (v : When) (scope : Scope)
    (c : Cause) (i : Input) :=
  (inspect u v i).map fun x =>
    (history w v i x, decideOn clock v scope c (screened w v i x) x)

theorem history_iff (w v i x) :
    history w v i x=some true ↔ ∃ p, i.prior=some p ∧ LiveAt w v i.ledger x p := by
  cases k : i.prior with
  | none => simp [history,k]
  | some p =>
    by_cases j : p.denial.act=.issue
    · simp [history,k,j,standing_iff]
    · simp [history,k,j,LiveAt]

theorem read_iff (u w clock v scope c i h r) :
    read u w clock v scope c i=some (h,r) ↔
    ∃ x, Course u v i x ∧ history w v i x=h ∧
      decideOn clock v scope c (screened w v i x) x=r := by
  rw [read,Option.map_eq_some']
  simp only [inspect_iff,Prod.mk.injEq]

theorem range_iff (u w clock v scope c i z) :
    (read u w clock v scope c i).bind (fun y => y.2.protectedPart) = some z ↔
    ∃ x, Course u v i x ∧ Covered clock v scope (screened w v i x) x z := by
  simp only [read,←inspect_iff,←During.allowed_iff]
  cases inspect u v i <;> simp [decideOn,Option.map,Option.bind]

theorem money {u w clock v scope c i h r} (k : read u w clock v scope c i=some (h,r)) :
    Received r.account.original i.ledger.file.cut (i.ledger.entries.map Entry.paid)
      (total i.ledger.entries) ∧
    total i.ledger.entries + r.account.left=r.account.original.units := by
  obtain ⟨x,f,_,rfl⟩ := (read_iff ..).mp k
  exact Copies.money f.1 v

theorem unprotected {u w clock v scope c i r}
    (k : read u w clock v scope c i=some (some false,r)) :
    r.previous=false ∧
    ∀ z, r.protectedPart=some z → r.fresh=true ∧ total i.ledger.entries=z.lo := by
  obtain ⟨x,_,s,rfl⟩ := (read_iff ..).mp k
  have e : (screened w v i x).prior=none := by
    cases q : i.prior with
    | none => simp [screened,q,Option.filter]
    | some p =>
      by_cases m : p.denial.act=.issue
      · simp [history,q,m] at s
        simp [screened,q,m,s,Option.filter]
      simp [history,q,m] at s
  constructor
  · simp [decideOn,priorOpen,e,Option.any]
  intro z t
  obtain ⟨o,j,f,_,d,rfl⟩ := (During.allowed_iff ..).mp t
  refine ⟨(During.active_iff ..).mpr ⟨o,j,f,?_⟩,rfl⟩
  rcases d with d|⟨_,d⟩
  · exact d
  simp [Carried,e] at d

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Past
