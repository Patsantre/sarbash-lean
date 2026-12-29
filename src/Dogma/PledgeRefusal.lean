import Dogma.PledgeGateTrials
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Personal.Transfer.Collateral.Damage.Denial




def debt (i : Input) (v : Timing) (o : Offer) (t : Moment) :=
  Refusal.stops i.file.payment.primary.b i.file.payment.i.surety o.request t
    (duringTerm v i.file i.facts.starts o).denials

inductive Effect where
  | declinedAll | declinedOwn
  deriving Repr, DecidableEq

def read (i : Input) (v : Timing) (s : Size) (t : Moment) : Option Effect :=
  match i.offer with
  | none => none
  | some o =>
    if debt i v o t then some .declinedAll
    else if s=.alsoLiability ∧ limitedAt t i v o=true then some .declinedOwn
    else none

def counts (i : Input) (v : Timing) (o : Offer) (d : Refusal.Denial) : Prop :=
  let live := liveAt i.file i.facts.starts
  let a := o.request.offered
  match v with
  | .allRefusals => True
  | .atRefusal => live d.when_=true ∧
    (a.what.giver=i.file.payment.primary.b.debtor ∨ live a.time=true)
  | .bothActs => live d.when_=true ∧ live a.time=true

def Identified (i : Input) (v : Timing) (o : Offer) (d : Refusal.Denial) (t : Moment) :=
  let x := o.request.offered
  d ∈ o.denials ∧ counts i v o d ∧ d.proposal=x.uid ∧
  d.byWhom=i.file.payment.primary.b.creditor ∧
  x.time.earlier d.when_=true ∧ d.when_.through t=true

theorem who (i v o d) :
    d ∈ (duringTerm v i.file i.facts.starts o).denials ↔
    d ∈ o.denials ∧ counts i v o d := by
  cases v <;> simp [duringTerm,counts,List.mem_filter]

theorem act (i v o t n) :
    Refusal.stops {i.file.payment.primary.b with units:=n} i.file.payment.i.surety
      o.request t (duringTerm v i.file i.facts.starts o).denials=true ↔
    Refusal.good {i.file.payment.primary.b with units:=n} i.file.payment.i.surety
      o.request=true ∧ ∃ d, Identified i v o d t := by
  simp only [Refusal.stops,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,who,Identified,and_assoc]

theorem all_iff (i v s t) : read i v s t=some .declinedAll ↔
    ∃ o, i.offer=some o ∧
      Refusal.good i.file.payment.primary.b i.file.payment.i.surety o.request=true ∧
      ∃ d, Identified i v o d t := by
  cases h : i.offer with
  | none => simp [read,h]
  | some o =>
    simp only [read,h,Option.some.injEq,exists_eq_left']
    refine Iff.trans ?_ (show debt i v o t=true ↔ _ from act i v o t i.file.payment.primary.b.units)
    cases debt i v o t <;> cases s <;> cases limitedAt t i v o <;> simp

theorem distinct (t i v o) (own : limitedAt t i v o=true) : debt i v o t=false := by
  obtain ⟨_,_,_,_,lt,stop⟩ := (limitedAt_iff ..).mp own
  obtain ⟨_,_,_,_,_,_,_,_,n,_⟩ := (Refusal.stop_iff ..).mp stop
  refine Bool.eq_false_iff.mpr (fun all => ?_)
  obtain ⟨_,_,_,_,_,_,_,_,m,_⟩ := (Refusal.stop_iff ..).mp all
  exact Nat.ne_of_lt lt (n.symm.trans m)

theorem own_iff (i v s t) : read i v s t=some .declinedOwn ↔
    s=.alsoLiability ∧ ∃ o, i.offer=some o ∧
    o.request.offered.what.giver=i.file.payment.i.surety ∧
    liveAt i.file i.facts.starts o.request.offered.time=true ∧
    Inheritance.Conditions i.file i.data o.request.offered.time ∧
    0<Inheritance.cap i.file ∧ Inheritance.cap i.file<i.file.payment.primary.b.units ∧
    Refusal.good {i.file.payment.primary.b with units:=Inheritance.cap i.file}
      i.file.payment.i.surety o.request=true ∧ ∃ d, Identified i v o d t := by
  cases h : i.offer with
  | none => simp [read,h]
  | some o =>
    have eq := limitedAt_iff t i v o
    dsimp only at eq
    rw [act] at eq
    simp only [read,h,Option.some.injEq,exists_eq_left']
    refine Iff.trans ?_ (and_congr Iff.rfl eq)
    cases k : limitedAt t i v o
    · cases debt i v o t <;> simp
    simp [distinct t i v o k]

end Dogma.Personal.Transfer.Collateral.Damage.Denial
