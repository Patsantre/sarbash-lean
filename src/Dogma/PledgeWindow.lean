import Dogma.PledgePaired
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Personal.Transfer.Collateral.Damage

inductive Period where
  | events
  | continuous
  deriving Repr, DecidableEq
inductive Stage where
  | start | change | call | interruption
  deriving Repr, DecidableEq

def inclusive (live : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => live start
  | n+1 => inclusive live start n && live (start+n+1)

theorem inclusive_iff (live start n) :
    inclusive live start n=true ↔ ∀ d, start≤d → d≤start+n → live d=true := by
  induction n with
  | zero =>
    constructor
    · intro h d a b
      have : d=start := by omega
      exact this ▸ (show live start=true from h)
    · intro h; exact h start (by omega) (by omega)
  | succ n ih =>
    rw [inclusive,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨a,b⟩ d x y
      by_cases q : d≤start+n
      · exact a d x q
      rw [show d=start+n+1 by omega];exact b
    · intro h
      exact ⟨fun d a b => h d a (by omega),h _ (by omega) (by omega)⟩

def activeDays (i : Input) :=
  let x := i.facts.starts.day
  let y := i.file.payment.move.date.day
  if y<x then true else inclusive i.file.payment.i.activeOn x (y-x)

def window (v : Period) (i : Input) : Option Stage :=
  let live := liveAt i.file i.facts.starts
  if !live i.facts.starts then some .start
  else if !live i.facts.changed then some .change
  else if !live i.file.payment.move.date then some .call
  else if v=.continuous ∧ activeDays i=false then some .interruption
  else none

def Active (v : Period) (i : Input) :=
  liveAt i.file i.facts.starts i.facts.starts=true ∧
  liveAt i.file i.facts.starts i.facts.changed=true ∧
  liveAt i.file i.facts.starts i.file.payment.move.date=true ∧
  (v=.continuous → ∀ d, i.facts.starts.day≤d → d≤i.file.payment.move.date.day →
    i.file.payment.i.activeOn d=true)

theorem days (i) :
    activeDays i=true ↔ ∀ d, i.facts.starts.day≤d → d≤i.file.payment.move.date.day →
    i.file.payment.i.activeOn d=true := by
  simp only [activeDays]
  split
  · rename_i h; exact iff_of_true rfl (fun d a b => by omega)
  · rename_i h;rw [inclusive_iff,Nat.add_sub_of_le (Nat.le_of_not_lt h)]

theorem window_iff (v i) : window v i=none ↔ Active v i := by
  simp only [Active,←days,window]
  cases liveAt i.file i.facts.starts i.facts.starts <;>
    cases liveAt i.file i.facts.starts i.facts.changed <;>
    cases liveAt i.file i.facts.starts i.file.payment.move.date <;>
    cases v <;> cases activeDays i <;> simp

theorem alwaysLive (w l i a b) (ok : (a,b) ∈ readings w l i) :
    window .events i=none := by
  have p := ((readings_iff ..).mp ok).1
  obtain ⟨x,y,first,last,_⟩ := inForce _ _ _ _ _ p
  obtain ⟨⟨_,⟨adm,_,_⟩,_⟩,_⟩ := (compare_iff ..).mp p
  obtain ⟨_,_,h,_,_⟩ := (ordinary ..).mp adm
  obtain ⟨_,_,_,_,_,_,_,active,early,_⟩ := h
  have before : i.facts.starts.through i.file.payment.move.date=true := by
    rw [Moment.before_iff] at first last
    rw [Moment.through_iff]
    omega
  exact (window_iff ..).mpr ⟨x,y,by simp [liveAt,before,early,active],by intro;contradiction⟩

inductive Size where
  | whole
  | alsoLiability
  deriving Repr, DecidableEq

def whole (i : Input) (v : Timing) (o : Offer) :=
  Refusal.stops i.file.payment.primary.b i.file.payment.i.surety o.request
    i.file.payment.move.date (duringTerm v i.file i.facts.starts o).denials

def limitedAt (cut : Moment) (i : Input) (v : Timing) (o : Offer) :=
  let t := o.request.offered.time
  let p := i.file.payment.i.surety
  let d := i.file.payment.primary.b
  o.request.offered.what.giver==p && liveAt i.file i.facts.starts t &&
  (Inheritance.own i.file i.data t).any fun q =>
    decide (q.qty<d.units) && Refusal.stops {d with units:=q.qty} p o.request
      cut (duringTerm v i.file i.facts.starts o).denials

def limited (i : Input) (v : Timing) (o : Offer) := limitedAt i.file.payment.move.date i v o

theorem limitedAt_iff (cut i v o) :
    limitedAt cut i v o=true ↔
    let b := i.file
    let a := o.request.offered
    a.what.giver=b.payment.i.surety ∧ liveAt b i.facts.starts a.time=true ∧
    Inheritance.Conditions b i.data a.time ∧
    0<Inheritance.cap b ∧ Inheritance.cap b<b.payment.primary.b.units ∧
    Refusal.stops {b.payment.primary.b with units:=Inheritance.cap b} b.payment.i.surety
       o.request cut (duringTerm v b i.facts.starts o).denials=true := by
  have own : ∀ n, (∃ q, Inheritance.own i.file i.data o.request.offered.time=some q ∧ q.qty=n) ↔
      Inheritance.Conditions i.file i.data o.request.offered.time ∧
      0<Inheritance.cap i.file ∧ Inheritance.cap i.file=n := by
    intro n
    simp [Inheritance.own_iff,and_assoc]
  simp only [limitedAt,Bool.and_eq_true,beq_iff_eq,and_assoc]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  cases h : Inheritance.own i.file i.data o.request.offered.time with
  | none =>
    have a := own (Inheritance.cap i.file)
    simp [h] at a
    simp only [Option.any,Bool.false_eq_true,false_iff]
    intro q
    have z := a q.1
    omega
  | some q =>
    obtain ⟨a,b,rfl⟩ := (Inheritance.own_iff ..).mp h
    simp [Option.any,a,b]
theorem limited_iff ( i v o) :
    limited i v o=true ↔
    let b := i.file
    let a := o.request.offered
    a.what.giver=b.payment.i.surety ∧ liveAt b i.facts.starts a.time=true ∧
    Inheritance.Conditions b i.data a.time ∧
    0<Inheritance.cap b ∧ Inheritance.cap b<b.payment.primary.b.units ∧
    Refusal.stops {b.payment.primary.b with units:=Inheritance.cap b} b.payment.i.surety
       o.request b.payment.move.date (duringTerm v b i.facts.starts o).denials=true :=
  limitedAt_iff ..

end Dogma.Personal.Transfer.Collateral.Damage
