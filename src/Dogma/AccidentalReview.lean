import Dogma.AccidentalRivals
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Gain.Accident
open One.GainReturn.Movement





structure Register where
  event : Key
  deal : Deal
  date : Moment
  source : Key
  thoughtDue : Option Key
  first : Person
  second : Person
  asset : Object
  deriving Repr, DecidableEq

def Register.flip (r : Register) := {r with first:=r.second,second:=r.first}

def label (z : Shift) : Register :=
  ⟨z.event,z.deal,z.time,z.causeId,z.thoughtDue,z.fromOwner,z.beneficiary,z.asset⟩

def listed (r : Register) (z : Shift) := r == label z || r.flip == label z

theorem orderNeutral (r z) : listed (Register.flip r) z = listed r z := by
  change (r.flip == label z || r == label z) = (r == label z || r.flip == label z)
  exact Bool.or_comm _ _

structure File where
  episode : Episode
  cut : Moment
  identified : Register
  debts : Inventory
  complete : Evidence
  checks : List Alternative

def permitted (z : Shift) (f : File) :=
  listed f.identified z && absent z f.debts && f.complete == .yes &&
    f.checks.all (fun a => innocent (assess z a))

def Clear (z : Shift) (f : File) :=
  (f.identified=label z ∨ f.identified.flip=label z) ∧ NoDebt z f.debts ∧ f.complete=.yes ∧
    ∀ a∈f.checks, Separate z a

theorem permitted_iff (z f) : permitted z f=true ↔ Clear z f := by
  simp only [permitted,Clear,listed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,absent_iff,List.all_eq_true,
    separate,and_assoc]

def title (f : File) : Option Bond := do
  let z ← observe f.episode f.cut
  if permitted z f then some (claim z) else none



def Owed (f : File) (b : Bond) :=
  ∃ z, Observed f.episode f.cut z ∧ Clear z f ∧ b=claim z

theorem title_iff (f b) : title f=some b ↔ Owed f b := by
  cases m : observe f.episode f.cut with
  | none => simp [title,Owed,←observe_iff,m]
  | some z =>
    cases k : permitted z f <;> simp [title,Owed,←observe_iff,←permitted_iff,m,k]
    exact eq_comm

inductive Gap where
  | ownership | date | debtList (e : Evidence) | claims | rivalList (e : Evidence)
  deriving DecidableEq,Repr

def gaps (z : Shift) (f : File) : List Gap :=
  (if listed f.identified z then [] else [Gap.ownership]) ++
  (if f.debts.date=z.time then [] else [.date]) ++
  (if f.debts.complete=.yes then [] else [.debtList f.debts.complete]) ++
  (if f.debts.rights.any (fun b => b.creditor == z.beneficiary &&
     b.debtor == z.fromOwner && decide (0<b.units)) then [.claims] else []) ++
  (if f.complete=.yes then [] else [.rivalList f.complete])

theorem covered (z f) : gaps z f=[] ↔
    (f.identified=label z ∨ f.identified.flip=label z) ∧ NoDebt z f.debts ∧ f.complete=.yes := by
  simp only [gaps,listed,Bool.or_eq_true,←absent_iff,absent,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    List.append_eq_nil,and_assoc]
  by_cases h : f.identified=label z <;> simp [h,← Bool.not_eq_true,List.any_eq_true]

structure Analysis where
  change : Shift
  missing : List Gap
  findings : List (Reference × Finding)
  demand : Option Bond

def findings (z : Shift) (f : File) :=
  f.checks.map fun a => (a.linked,assess z a)

def review (f : File) : Option Analysis :=
  (observe f.episode f.cut).map fun z => ⟨z,gaps z f,findings z f,title f⟩

theorem noDirectionGiven (f : File) :
    review {f with identified:=f.identified.flip}=review f ∧
    title {f with identified:=f.identified.flip}=title f := by
  cases o : observe f.episode f.cut <;> simp [review,title,o,gaps,permitted,orderNeutral,findings]

theorem published (f b) :
    (∃ r, review f=some r ∧ r.demand=some b) ↔ Owed f b := by
  rw [←title_iff]
  cases h : observe f.episode f.cut with
  | none => simp [review,title,h]
  | some z => simp [review,h]

theorem noBlindSpot (f z) :
    permitted z f=true ↔ gaps z f=[] ∧
      ∀ a∈findings z f, a.2=.different ∨ a.2=.excluded := by
  have h : ∀ x, innocent x=true ↔ x=.different ∨ x=.excluded := by
    intro x;cases x <;> decide
  rw [permitted_iff,covered]
  simp only [Clear,findings,←separate,h,List.mem_map]
  constructor
  · rintro ⟨a,b,c,r⟩
    refine ⟨⟨a,b,c⟩,?_⟩
    rintro _ ⟨y,m,rfl⟩;exact r y m
  · rintro ⟨⟨a,b,c⟩,r⟩
    exact ⟨a,b,c,fun y m => r _ ⟨y,m,rfl⟩⟩

theorem unique (f z b) (o : Observed f.episode f.cut z) :
    title f=some b ↔ Clear z f ∧ b=claim z := by
  rw [title_iff]
  constructor
  · rintro ⟨y,k,c,d⟩
    have eq := Option.some.inj (((observe_iff ..).mpr k).symm.trans ((observe_iff ..).mpr o))
    subst y
    exact ⟨c,d⟩
  · rintro ⟨c,d⟩;exact ⟨z,o,c,d⟩

theorem basis (f b) (p : title f=some b) :
    ∃ z, Observed f.episode f.cut z ∧ Clear z f ∧
      b.basis=.enrichment ∧ b.debtor=z.beneficiary ∧ b.creditor=z.fromOwner ∧
      b.debtor≠b.creditor ∧ b.object=z.asset ∧ b.units=z.amount ∧ 0<b.units ∧
      z.time.through f.cut=true ∧
      (∀ x∈f.debts.rights, x.creditor=b.debtor → x.debtor=b.creditor → x.units=0) := by
  obtain ⟨z,k,c,rfl⟩ := (title_iff ..).mp p
  obtain ⟨ne,pos,tm⟩ := genuine _ _ _ k
  refine ⟨z,k,c,rfl,rfl,rfl,Ne.symm ne,rfl,rfl,pos,tm,?_⟩
  intro x m u v
  exact Nat.eq_zero_of_not_pos (fun a => c.2.1.2.2 x m ⟨u,v,a⟩)

theorem obstacle (f z a) (o : Observed f.episode f.cut z) (m : a∈f.checks)
    (link : a.linked=citation z) (k : ¬ NoRival z a.data) : title f=none := by
  cases p : title f with
  | none => rfl
  | some b =>
    have d := ((unique f z b o).mp p).1.2.2.2 a m
    rcases d with v|v
    · exact False.elim (v (congrArg Reference.event link))
    · exact False.elim (k v.2)

theorem noAccidentalContract (f z r) (o : Observed f.episode f.cut z)
    (m : Alternative.mk (citation z) (.instrument r) ∈ f.checks) : title f=none :=
  obstacle f z _ o m rfl (by simp [NoRival])

theorem noAccidentalDelict (f z i) (o : Observed f.episode f.cut z)
    (m : Alternative.mk (citation z) (.loss i) ∈ f.checks)
    (h : One.Injury.Title.Delict (event z i) (position z) z.time) : title f=none :=
  obstacle f z _ o m rfl (fun k => k.2 h)

end Dogma.Gain.Accident
