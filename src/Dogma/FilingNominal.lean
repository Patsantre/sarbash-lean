import Dogma.OptionalFilingResult




set_option autoImplicit false
namespace Dogma.Optional.Filing.Nominal
open Alternative Time Demand

def piece (f : File) :=
  received f && f.i.h.tender.any (fun b => decide (b.offer.what.units < f.i.z.backup.units))

def PartReceived (f : File) :=
  ∃ b, f.i.h.tender=some b ∧ Countable f b ∧ Taken f b ∧
    b.offer.what.units < f.i.z.backup.units

theorem piece_iff (f) : piece f=true ↔ PartReceived f := by
  cases k : f.i.h.tender with
  | none => simp [piece,k,PartReceived,Option.any]
  | some b => simp [piece,k,PartReceived,Filing.received_iff _ _ k,Option.any,and_assoc]

def fit (f : File) :=
  decide (scope f.i.x f.i.z=.applicable) && compatible f.i.h &&
    f.i.a.fromTime.through f.i.t &&
    !(f.statement.any fun e => decide (e.uid ∈ identifiers f.i.h)) &&
    (!discrepancy f.i.a f.i.z f.i.t f.i.h || piece f)

def Eligible (f : File) :=
  (classify f.i.x=.optional f.i.z ∧ f.i.z.backup.mode=.doAct) ∧ Consistent f.i.h ∧
  f.i.a.fromTime.through f.i.t=true ∧ Separate f ∧
  (discrepancy f.i.a f.i.z f.i.t f.i.h=true → PartReceived f)

theorem fit_iff (f) : fit f=true ↔ Eligible f := by
  have e : (!(f.statement.any fun e => decide (e.uid ∈ identifiers f.i.h)))=true ↔ Separate f := by
    cases k : f.statement <;> simp [Separate,k,Option.any]
  simp only [fit,Eligible,Bool.and_eq_true,decide_eq_true_eq,scope_iff,compatible_iff,e,and_assoc,
    Bool.or_eq_true,Bool.not_eq_true,piece_iff]
  cases discrepancy f.i.a f.i.z f.i.t f.i.h <;> simp

theorem inclusion {f} (h : Filing.Valid f) : Eligible f :=
  ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2,fun k => False.elim (h.1.2.2.2 k)⟩

theorem change (f) :
    fit f=true ∧ status f≠.ready ↔
      Eligible f ∧ discrepancy f.i.a f.i.z f.i.t f.i.h=true ∧ PartReceived f := by
  rw [fit_iff,Ne,status_iff]
  constructor
  · rintro ⟨ok,bad⟩
    have k : discrepancy f.i.a f.i.z f.i.t f.i.h=true := by
      apply Classical.byContradiction
      intro j
      exact bad ⟨⟨ok.1,ok.2.1,ok.2.2.1,j⟩,ok.2.2.2.1⟩
    exact ⟨ok,k,ok.2.2.2.2 k⟩
  · rintro ⟨ok,k,_⟩
    exact ⟨ok,fun h => h.1.2.2.2 k⟩

def hasChoice (f : File) (p : Person) :=
  if fit f then some (p==f.i.z.authorized) else none

def canStart (r : Rule) (f : File) (s : Step) :=
  if fit f && (slot f s).available then some (right r f.i s) else none

theorem choice_iff (f p) : hasChoice f p=some true ↔ Eligible f ∧ p=f.i.a.d := by
  by_cases v : Eligible f
  · have e := ((optional_iff ..).mp v.1.1).2.2.2.2.1
    simp [hasChoice,fit_iff,v,e]
  · simp [hasChoice,fit_iff,v]

theorem start_iff (r f s) : canStart r f s=some .yes ↔
    Eligible f ∧ Room f s ∧ Directed f.i s ∧ Window r f.i s := by
  cases h : fit f <;> cases j : (slot f s).available <;>
    simp [canStart,h,j,←fit_iff,←slot_iff,right_iff]

theorem debtorOnly {r f s} (h : canStart r f s=some .yes) :
    hasChoice f s.what.actor=some true ∧ s.what.actor≠f.i.a.k ∧ s.what.to=f.i.a.k ∧
    menu f.i.t f.i.x f.i.z.backup=some false := by
  obtain ⟨v,_,a,_⟩ := (start_iff ..).mp h
  have p := ((optional_iff ..).mp v.1.1).2
  exact ⟨(choice_iff ..).mpr ⟨v,a.2.2.1⟩,a.2.2.1 ▸ p.1.1,
    a.2.2.2.1,Menu.reserveNever _ _ v.1.1 _⟩

end Dogma.Optional.Filing.Nominal
