import Dogma.ElectionAgreementLegacy





set_option autoImplicit false
namespace Dogma.UnlikeChoice
open Alternative MixedElection MixedElection.History

inductive Check where
  | original | successor | period | title | order | entries | notices
  | coincidence | crossing | receipt
  deriving Repr, DecidableEq

variable (h : History)

def test : Check → Bool
  | .original => h.old.suitable
  | .successor => h.now.suitable
  | .period => h.old.fromTime.through h.m.date && h.m.date.through h.t
  | .title => !h.old.suitable || full h.f
  | .order => Trace.ordered h.xs
  | .entries => h.xs.all fun x => x.uid != h.m.id && coherent x &&
      x.time.through h.t && Clock.moment h.v.count x == some x.time
  | .notices => Cession.Mail.sequenceOK h.box h.m h.t
  | .coincidence => h.xs.all fun x => !(h.relevant x && x.time == h.m.date) || Both.oral x
  | .crossing => !(h.xs.any h.crossing)
  | .receipt => !(h.xs.any fun x => h.former x && Cession.Mail.undecided h.box x.time h.m)

def Valid : Check → Prop
  | .original => Admissible h.old
  | .successor => Admissible h.now
  | .period => h.old.fromTime.through h.m.date = true ∧ h.m.date.through h.t = true
  | .title => Admissible h.old → Title h.f
  | .order => Trace.Admissible h.xs
  | .entries => ∀ x ∈ h.xs, x.uid ≠ h.m.id ∧ coherent x = true ∧
      x.time.through h.t = true ∧ Clock.moment h.v.count x = some x.time
  | .notices => Cession.Mail.ConsistentDates h.box h.m h.t
  | .coincidence => ∀ x ∈ h.xs, h.relevant x = true → x.time = h.m.date →
      ∃ u b, x.what.way = .oral u b
  | .crossing => ∀ x ∈ h.xs, h.crossing x ≠ true
  | .receipt => ∀ x ∈ h.xs, h.Former x → Cession.Mail.undecided h.box x.time h.m ≠ true

def Ready := ∀ i, Valid h i

def failures : List Check :=
  [.original, .successor, .period, .title, .order, .entries, .notices,
   .coincidence, .crossing, .receipt].filter fun i => !test h i

theorem test_iff (i) : test h i = true ↔ Valid h i := by
  cases i with
  | title =>
    by_cases a : Admissible h.old
    · simp [test,Valid,suitable_iff,←Bool.not_eq_true,a,full_iff h.f a]
    · simp [test,Valid,suitable_iff,←Bool.not_eq_true,a]
  | coincidence =>
    rw [test,List.all_eq_true,Valid]
    apply forall_congr'
    intro x
    cases w : x.what.way <;> by_cases k : x.time = h.m.date <;>
      cases e : h.relevant x <;> simp [Both.oral,w,e,k]
  | crossing | receipt =>
    simp only [test,Valid,Bool.not_eq_true',←Bool.not_eq_true,List.any_eq_true,
      Bool.and_eq_true,former_iff,not_exists,not_and,Ne]
  | _ => simp [test,Valid,suitable_iff,Trace.ordered_iff,List.all_eq_true,and_assoc,
      Cession.Mail.sequence_iff]

theorem failure_iff (i) : i ∈ failures h ↔ ¬Valid h i := by
  rw [failures,List.mem_filter]
  have k : i ∈ ([.original, .successor, .period, .title, .order, .entries, .notices,
      .coincidence, .crossing, .receipt] : List Check) := by cases i <;> decide
  simp [k,←Bool.not_eq_true,test_iff]

theorem clear_iff : failures h = [] ↔ Ready h := by
  constructor
  · intro e i
    apply Classical.byContradiction
    intro no
    have k := (failure_iff h i).mpr no
    simp [e] at k
  · intro g
    cases e : failures h with
    | nil => rfl
    | cons i is => exact False.elim ((failure_iff h i).mp (by simp [e]) (g i))

theorem title (g : Ready h) : Title h.f := g .title (g .original)
theorem fullTitle (g : Ready h) : full h.f = true :=
  (full_iff h.f (g .original)).mpr (title h g)



theorem picked (o x) (ord : Trace.Admissible h.xs) :
    Both.pick h o = some x ↔ Both.Fixed h o x := by
  have l : Both.first h o = some x ↔ Both.Before h o x :=
    first_iff _ _ _ _ _ (Trace.ordered_subset ord _)
  have r : Both.second h o = some x ↔ Both.After h o x := by
    rw [Both.second,Trace.earliest _ (Both.right h o) _ (Trace.ordered_subset ord _)]
    simp only [Trace.First,Both.After,candidate_iff]
  have free : Both.first h o = none ↔ Both.StillFree h o := by
    simp only [Both.first,Trace.missing,Both.StillFree,Ne,can_iff]
  rw [Both.pick,Both.Fixed,←l,←r,←free]
  cases Both.first h o <;> simp

theorem authority (o x p) (g : Ready h) :
    Both.who h o x = p ↔ Authority h.v (Both.source h o x) x.time p := by
  apply power_iff
  unfold Both.source
  split
  · exact g .original
  · exact g .successor

theorem finding_iff (o f) (g : Ready h) :
    Both.finding h o = f ↔ Both.Permitted h o f := by
  cases f with
  | openChoice p =>
    simp only [Both.Permitted]
    rw [←Both.vacant,←power_iff _ _ _ _ (g .successor),Both.finding]
    cases Both.pick h o with
    | none => simp
    | some y => simp only; split <;> simp
  | satisfiedBefore x p | bound x p _ _ =>
    simp only [Both.Permitted]
    rw [←picked h o x (g .order),←authority h o x p g,←h.before_iff,Both.finding]
    cases Both.pick h o with
    | none => simp
    | some y =>
      by_cases e : y = x
      · subst y
        cases k : h.xs.any (satisfies h.old x h.m.date) <;>
          simp [-List.any_eq_true,k,←History.balance_iff]
      · simp only; split <;> simp [e]

def run (o : Both.Order) : Option Finding :=
  if failures h = [] then some (Both.finding h o) else none

def pairs : List (Both.Order × Finding) :=
  if failures h = [] then
    [(.speechFirst,Both.finding h .speechFirst),(.transferFirst,Both.finding h .transferFirst)]
  else []

theorem run_iff (o f) : run h o = some f ↔ Ready h ∧ Both.Permitted h o f := by
  by_cases g : Ready h
  · simp [run,clear_iff,g,finding_iff h o f g]
  · simp [run,clear_iff,g]

theorem refused (o) : run h o = none ↔ ∃ i, ¬Valid h i := by
  simp [run,clear_iff,Ready]

theorem member (o f) : (o,f) ∈ pairs h ↔ run h o = some f := by
  cases o <;> by_cases g : failures h = [] <;> simp [pairs,run,g,eq_comm]

theorem represented (o f) : (o,f) ∈ pairs h ↔ Ready h ∧ Both.Permitted h o f := by
  rw [member,run_iff]

theorem unique (o f z) (af : (o,f) ∈ pairs h) (az : (o,z) ∈ pairs h) : f = z :=
  Option.some.inj (((member ..).mp af).symm.trans ((member ..).mp az))



def common : Option Transfer.Answer :=
  let a := (run h .speechFirst).map Finding.forOld
  let b := (run h .transferFirst).map Finding.forOld
  if a = b then a else none

theorem common_iff (z) : common h = some z ↔
    ∀ o, ∃ f, (o,f) ∈ pairs h ∧ f.forOld = z := by
  have each (o) : (∃ f, (o,f) ∈ pairs h ∧ f.forOld = z) ↔
      (run h o).map Finding.forOld = some z := by
    simp only [member]
    cases run h o <;> simp
  simp only [each,common]
  split
  · next e => exact ⟨fun k o => by cases o; exact k; exact e.symm.trans k,fun a => a .speechFirst⟩
  · next e =>
    exact ⟨fun k => by contradiction,
      fun a => False.elim (e ((a .speechFirst).trans (a .transferFirst).symm))⟩

theorem noCommon : common h = none ↔
    (∃ i, ¬Valid h i) ∨
    (Ready h ∧ (Both.finding h .speechFirst).forOld ≠
      (Both.finding h .transferFirst).forOld) := by
  have bad : (∃ i, ¬Valid h i) ↔ ¬ Ready h := by simp [Ready]
  rw [bad]
  by_cases g : Ready h
  · simp [common,run,clear_iff,g]
  · simp [common,run,clear_iff,g]

end Dogma.UnlikeChoice
