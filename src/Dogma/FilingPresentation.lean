import Dogma.FilingNominalResult




set_option autoImplicit false
namespace Dogma.Optional.Filing.Nominal.Presentation
open Alternative Time Demand

def holder (x : Text) (z : Pair) : Option Person :=
  if classify x = .optional z then some z.authorized else none

theorem holder_iff (x z p) : holder x z=some p ↔
    x.evaluated=.hierarchy z ∧ Structure x.terms z ∧ p=x.terms.d := by
  by_cases k : classify x=.optional z
  · obtain ⟨a,g⟩ := (optional_iff ..).mp k
    have h := g.2.2.2.1
    simp only [holder,if_pos k,Option.some.injEq,a,g,true_and,h]
    exact eq_comm
  · rw [holder,if_neg k]
    simp only [optional_iff] at k
    simp [←and_assoc,k]

theorem exclusive {x z p} (h : holder x z=some p) (t : Moment) :
    p=x.terms.d ∧ p≠x.terms.k ∧ menu t x z.backup=some false := by
  obtain ⟨a,g,rfl⟩ := (holder_iff ..).mp h
  exact ⟨rfl,g.1.1,Menu.reserveNever x z ((optional_iff ..).mpr ⟨a,g⟩) t⟩

def Found (f : File) :=
  (classify f.i.x=.optional f.i.z ∧ f.i.z.backup.mode=.doAct) ∧ Consistent f.i.h ∧
  f.i.a.fromTime.through f.i.t=true ∧ Separate f

def first (f : File) :=
  decide (scope f.i.x f.i.z=.applicable) && compatible f.i.h &&
    f.i.a.fromTime.through f.i.t &&
    !(f.statement.any fun e => decide (e.uid ∈ identifiers f.i.h))

theorem first_iff (f) : first f=true ↔ Found f := by
  have e : (!(f.statement.any fun e => decide (e.uid ∈ identifiers f.i.h)))=true ↔ Separate f := by
    cases k : f.statement <;> simp [Separate,k,Option.any]
  simp only [first,Found,Bool.and_eq_true,decide_eq_true_eq,scope_iff,compatible_iff,e,and_assoc]

def must (r : Rule) (f : File) :=
  if first f && f.i.h.tender.isSome then some (due r f) else none

structure Decision where
  byTerms : Option Person
  duty : Option Verdict
  file : Option Finding
  mismatch : Bool
  deriving Repr, DecidableEq

def examine (r : Rule) (f : File) (s : Step) : Decision :=
  ⟨holder f.i.x f.i.z,must r f,check r f s,discrepancy f.i.a f.i.z f.i.t f.i.h⟩

theorem must_iff (r f s) :
    (examine r f s).duty=some .yes ↔ Found f ∧
      ∃ b, f.i.h.tender=some b ∧ Meets f b ∧ Window r f.i b.start := by
  cases l : f.i.h.tender with
  | none => simp [examine,must,l]
  | some b =>
    change must r f = some .yes ↔ _
    by_cases a : Found f
    · simp [must,l,first_iff,a,due_iff r f b l]
    · simp [must,first_iff,a]

theorem exactOffer (r f s b) (j : f.i.h.tender=some b) :
    (examine r f s).duty=some .yes ↔ Found f ∧ Meets f b ∧ Window r f.i b.start := by
  simp [must_iff,j]

theorem debtor {r f s b} (h : (examine r f s).duty=some .yes)
    (j : f.i.h.tender=some b) :
    (examine r f s).byTerms=some b.start.what.actor ∧
    b.start.what.actor=f.i.a.d ∧ b.start.what.to=f.i.a.k ∧
    b.start.what.actor≠f.i.a.k ∧ menu f.i.t f.i.x f.i.z.backup=some false := by
  obtain ⟨a,m,_⟩ := (exactOffer _ _ _ _ j).mp h
  have p := m.1.1.2.2.1
  have y : holder f.i.x f.i.z=some b.start.what.actor :=
    (holder_iff ..).mpr ⟨((optional_iff ..).mp a.1.1).1,((optional_iff ..).mp a.1.1).2,p⟩
  exact ⟨y,p,m.1.1.2.2.2.1,(exclusive y f.i.t).2⟩

theorem keep {r f s y} (h : check r f s=some y) {b} (e : f.i.h.tender=some b) :
    (examine r f s).file=some y ∧ (examine r f s).byTerms=some y.optionHolder ∧
    (examine r f s).duty=some y.duty := by
  obtain ⟨a,rfl⟩ := (check_iff ..).mp h
  have k : Found f := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩
  refine ⟨h,(holder_iff ..).mpr ⟨((optional_iff ..).mp a.1.1).1,
    ((optional_iff ..).mp a.1.1).2,rfl⟩,?_⟩
  simp [examine,must,e,first_iff,k]

theorem conflict {r f s} (h : (examine r f s).duty=some .yes) :
    (examine r f s).file=none ↔
    (examine r f s).mismatch=true ∧ ¬PartReceived f := by
  obtain ⟨a,_,_⟩ := (must_iff ..).mp h
  have e : first f=true := (first_iff ..).mpr a
  change check r f s=none ↔ discrepancy f.i.a f.i.z f.i.t f.i.h=true ∧ ¬PartReceived f
  unfold check
  change (if first f && (!discrepancy f.i.a f.i.z f.i.t f.i.h || piece f) then _ else _)=_ ↔ _
  rw [e,←piece_iff]
  cases discrepancy f.i.a f.i.z f.i.t f.i.h <;> cases piece f <;> simp

end Dogma.Optional.Filing.Nominal.Presentation
