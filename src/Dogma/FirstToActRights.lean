import Dogma.FirstToActTime



set_option autoImplicit false
namespace Dogma.FirstToAct
open ExchangeTime DefaultTime


inductive Argument where
  | mayAllow (controller : Person)
  deriving Repr, DecidableEq

def author (p : Papers) (b : Bool) :=
  (select p b).map fun s => Argument.mayAllow (p.bond s).debtor

theorem author_iff (p b a) : author p b = some (.mayAllow a) ↔
    ∃ s, First p b s ∧ (p.bond s).debtor = a := by
  simp only [author,← select_iff]
  cases select p b <;> simp



def fitDate (i : Input) (s : Side) (u : Basis) :=
  i.pact.last s.other == none &&
  (i.last s u).all (fun d => decide (i.pact.act.time.day ≤ d))

def Scope (i : Input) (s : Side) (u : Basis) :=
  First i.pact i.background s ∧ Record i ∧ i.pact.last s.other = none ∧
    ∀ d, LimitOf i s u d → i.pact.act.time.day ≤ d

theorem fitDate_iff (i s u) : fitDate i s u = true ↔
    i.pact.last s.other = none ∧ ∀ d, LimitOf i s u d → i.pact.act.time.day ≤ d := by
  simp only [← last_iff]
  cases h : i.last s u <;> simp [fitDate,h,Option.all]

structure Report where
  side : Side
  first : Bond
  following : Bond
  trigger : Nat
  portion : Nat
  agreedLast : Option Nat
  last : Option Nat
  period : Option Timing.Window
  given : Nat
  returned : Nat
  deriving Repr, DecidableEq

def project (i : Input) (u : Basis) (s : Side) : Report :=
  ⟨s,i.pact.bond s,i.pact.bond s.other,i.trigger s,i.portion s,
    i.pact.last s,i.last s u,second i s,i.paid s,i.paid s.other⟩

def read (i : Input) (u : Basis) : Option Report :=
  (select i.pact i.background).bind fun s =>
  if sound i && fitDate i s u then some (project i u s) else none

theorem project_iff (i u r) :
    read i u = some r ↔ Scope i r.side u ∧ project i u r.side = r := by
  simp only [Scope,← fitDate_iff,← select_iff,← sound_iff]
  unfold read
  rw [Option.bind_eq_some]
  constructor
  · rintro ⟨s,h,g⟩
    split at g
    · rename_i ok
      cases g
      exact ⟨⟨h,(Bool.and_eq_true ..).mp ok⟩,rfl⟩
    · contradiction
  · rintro ⟨⟨h,a,v⟩,g⟩
    exact ⟨r.side,h,by simp [a,v,g]⟩

def Describes (i : Input) (u : Basis) (r : Report) : Prop :=
  let s := r.side
  Scope i s u ∧ r.first = i.pact.bond s ∧ r.following = i.pact.bond s.other ∧
  (0 < r.trigger ∧ r.trigger ≤ (i.pact.bond s).units ∧
   Exchange.Dependency.test i.background r.trigger (i.pact.condition s.other) = true ∧
   ∀ n, n < r.trigger → Exchange.Dependency.test i.background n (i.pact.condition s.other) = false) ∧
  r.portion = i.portion s ∧ r.agreedLast = i.pact.last s ∧
  (∀ d, r.last = some d ↔ LimitOf i s u d) ∧
  (∀ w, r.period = some w ↔ ∃ e, Trigger i s e ∧
    w.start = e.time.day+1 ∧ w.last = e.time.day+i.pact.text.days) ∧
  Received (i.pact.bond s) i.now i.tape r.given ∧
  Received (i.pact.bond s.other) i.now i.tape r.returned

theorem option_unique {α : Type} (x y : Option α) (h : ∀ a, x = some a ↔ y = some a) :
    x = y := by
  cases x with
  | some a => exact ((h a).mp rfl).symm
  | none => cases y with
    | none => rfl
    | some a => exact (h a).mpr rfl

theorem read_iff (i u r) : read i u = some r ↔ Describes i u r := by
  rw [project_iff]
  constructor
  · rintro ⟨sc,h⟩
    have q := (threshold_iff _ _ _ sc.1 _).mp rfl
    have per := second_iff _ _ sc.2.1 sc.1
    unfold Describes
    dsimp only
    generalize r.side = s at *
    subst r
    exact ⟨sc,rfl,rfl,q,rfl,rfl,last_iff _ _ _,per,
      (received_iff ..).mp rfl,(received_iff ..).mp rfl⟩
  · rintro ⟨sc,a,z,k,n,d,l,w,g,t⟩
    have amount := (threshold_iff _ _ _ sc.1 _).mpr k
    have endDay := option_unique _ _ (fun m => (l m).trans (last_iff _ _ _ m).symm)
    have per := option_unique _ _ (fun v => (w v).trans (second_iff _ _ sc.2.1 sc.1 v).symm)
    refine ⟨sc,?_⟩
    cases r
    simp only [project,Report.mk.injEq]
    exact ⟨trivial,a.symm,z.symm,amount,n.symm,d.symm,endDay.symm,per.symm,
      (received_iff ..).mpr g,(received_iff ..).mpr t⟩



def Input.split (i : Input) (s : Side) := Ratio.Input.separable (i.rule s)
def Input.measured (i : Input) (s : Side) :=
  i.split s && i.split s.other &&
    Ratio.valid (i.rate s) (i.pact.bond s).units (i.pact.bond s.other).units

def Measured (i : Input) (s : Side) :=
  i.split s = true ∧ i.split s.other = true ∧
  Ratio.Allocation (i.rate s) (i.pact.bond s).units (i.pact.bond s.other).units

theorem measured_iff (i s) : Input.measured i s = true ↔ Measured i s := by
  simp [Input.measured,Measured,Ratio.valid_iff,and_assoc]

def extent (i : Input) (s : Side) : Ratio.Cap :=
  let p := (i.pact.bond s).units
  let q := (i.pact.bond s.other).units
  if i.measured s then
    .part (Ratio.band (i.rate s) p q (i.portion s) (i.paid s) (i.paid s.other))
  else if i.paid s = 0 ∧ i.paid s.other = 0 ∧ i.portion s = p then
    Ratio.natural (i.split s.other) q
  else .outside

def Within (i : Input) (s : Side) (n : Nat) : Prop :=
  let p := (i.pact.bond s).units
  let q := (i.pact.bond s.other).units
  let v := i.rate s
  let w := Ratio.weight v p q
  let d := Ratio.den v p
  (Measured i s ∧ 0 < n ∧ w (i.paid s) + n*d ≤ w (i.portion s) ∧
    (i.paid s.other + n)*d ≤ w (i.portion s)) ∨
  (¬ Measured i s ∧ i.paid s = 0 ∧ i.paid s.other = 0 ∧ i.portion s = p ∧
    0 < n ∧ n ≤ q ∧ (i.split s.other = true ∨ n = q))

theorem extent_iff (i s n) : (extent i s).allows n = some true ↔ Within i s n := by
  cases h : i.measured s
  · simp only [extent,h,if_false,Bool.false_eq_true,Within,← measured_iff,
      false_and,false_or,not_false_eq_true,true_and]
    split
    · rename_i k
      simp [Ratio.natural_iff,k.1,k.2.1,k.2.2]
    · rename_i k
      simp [Ratio.Cap.allows,← and_assoc]
      exact fun a b c => False.elim (k ⟨a,b,c⟩)
  · have m := (measured_iff ..).mp h
    simp only [extent,h,if_true,Ratio.Cap.allows,Option.some.injEq,
      Ratio.band_iff _ _ _ _ _ _ _ m.2.2,Within,m,true_and,not_true,false_and,or_false]

theorem proportional (i : Input) (s : Side) (n : Nat) (m : Measured i s)
    (v : i.rate s = .uniform) (all : i.portion s = (i.pact.bond s).units) :
    (extent i s).allows n = some true ↔
      0 < n ∧ n * (i.pact.bond s).units ≤
        ((i.pact.bond s).units - i.paid s) * (i.pact.bond s.other).units ∧
      i.paid s.other + n ≤ (i.pact.bond s.other).units := by
  simp only [extent,(measured_iff ..).mpr m,if_true,v,all,Ratio.Cap.allows,Option.some.injEq]
  exact Ratio.uniform_iff _ _ _ _ _ m.2.2.1 m.2.2.2.1



def atStake (i : Input) (s : Side) : Ratio.Reason → ExchangeTime.Exchange
  | .waiting => (i.contract s).x
  | .overdue | .threat => i.x s

def enabled (x : ExchangeTime.Exchange) (d : Defence) :=
  joined x && x.reciprocal && openDebt x.advance && x.change != .excluded &&
    (d == .absent || !prevents x.advance)

def Enabled (x : ExchangeTime.Exchange) (d : Defence) :=
  Connected x ∧ x.reciprocal = true ∧ Open x.advance ∧ x.change ≠ .excluded ∧
    (d = .absent ∨ ¬ (Mora x.advance ∧ x.advance.noOtherWay = true))

theorem enabled_iff (x d) : enabled x d = true ↔ Enabled x d := by
  simp [enabled,Enabled,joined_iff,open_iff,prevents,← creditor_iff,not_and,and_assoc]
  cases h : creditorLate x.advance <;> simp [h]

def waitCap (i : Input) (s : Side) :=
  Ratio.natural (i.split s.other) ((i.pact.bond s.other).units - i.paid s.other)

def protection (i : Input) (s : Side) (u : Basis) (d : Defence)
    (r : Ratio.Reason) (w : Way) : Ratio.Cap :=
  if enabled (atStake i s r) d then
    match r with
    | .waiting => if i.change == .waitUntilFull && w == .stop then waitCap i s else .barred
    | .overdue => if due u (i.x s) then extent i s else .barred
    | .threat => if (i.last s u).isSome && !due u (i.x s) && i.obvious then extent i s else .barred
  else .barred

def Protected (i : Input) (s : Side) (u : Basis) (d : Defence)
    (r : Ratio.Reason) (w : Way) (n : Nat) :=
  Enabled (atStake i s r) d ∧
  match r with
  | .waiting =>
    let left := (i.pact.bond s.other).units - i.paid s.other
    i.change = .waitUntilFull ∧ w = .stop ∧ 0 < n ∧ n ≤ left ∧
      (i.split s.other = true ∨ n = left)
  | .overdue => Past u (i.x s) ∧ Within i s n
  | .threat => (∃ m, LimitOf i s u m) ∧ ¬ Past u (i.x s) ∧ i.obvious = true ∧ Within i s n

theorem protection_iff (i s u d r w n) :
    (protection i s u d r w).allows n = some true ↔ Protected i s u d r w n := by
  have ex : (Input.last i s u).isSome = true ↔ ∃ m, LimitOf i s u m := by
    simp only [← last_iff]
    cases i.last s u <;> simp
  cases r <;> simp only [protection,Protected,Ratio.guard_iff,enabled_iff,
    Bool.and_eq_true,beq_iff_eq,waitCap,Ratio.natural_iff,
    Bool.not_eq_true,due_iff,extent_iff,ex,and_assoc]
  · split
    · rename_i t
      simp [Ratio.natural_iff,t.1,t.2]
    · rename_i t
      simp [Ratio.Cap.allows,← and_assoc,t]
  · simp [← due_iff]

inductive Authority where | law | stipulation
  deriving Repr, DecidableEq



structure Special where
  name : Key
  target : Bond
  basis : Authority
  requirements : Evidence
  deriving Repr, DecidableEq

structure EvidenceOfLoss where
  facts : Consequence
  measures : List Special := []
  deriving Repr, DecidableEq

inductive Question where
  | expired | missed | creditorLate | debtorLate | delayedAtLimit
  | protect (reason : Ratio.Reason) (way : Way) (size : Nat)
  | damages | penalty | other (name : Key) (basis : Authority)
  deriving Repr, DecidableEq

def recorded (h : EvidenceOfLoss) (b : Bond) (k : Key) (a : Authority) (e : Evidence) :=
  decide (⟨k,b,a,e⟩ ∈ h.measures)

def consistent (h : EvidenceOfLoss) (b : Bond) (k : Key) (a : Authority) :=
  let fact := recorded h b k a
  !fact .conflict && !(fact .yes && fact .no) &&
    (!fact .unknown || fact .yes || fact .no)

def check (i : Input) (s : Side) (u : Basis) (d : Defence) (h : EvidenceOfLoss) :
    Question → Option Bool
  | .expired => some (due u (i.x s))
  | .missed => some (late u (i.x s))
  | .creditorLate => some (DefaultTime.creditorLate (i.x s).advance)
  | .debtorLate => some (owingLate u (i.x s))
  | .delayedAtLimit => some (delay u (i.x s))
  | .protect r w n => (protection i s u d r w).allows n
  | .damages => some (damages u (i.x s) h.facts)
  | .penalty => some (penalty .with328 u (i.x s) h.facts)
  | .other k a =>
    if consistent h (i.pact.bond s) k a then
      some (joined (i.x s) && delay u (i.x s) && h.facts.answerable &&
        recorded h (i.pact.bond s) k a .yes)
    else none

def Grounds (i : Input) (s : Side) (u : Basis) (d : Defence) (h : EvidenceOfLoss) :
    Question → Prop
  | .expired => Past u (i.x s)
  | .missed => Missed u (i.x s)
  | .creditorLate => Mora (i.x s).advance
  | .debtorLate => Open (i.x s).advance ∧ Past u (i.x s) ∧
      ¬ (Mora (i.x s).advance ∧ i.noOtherWay = true)
  | .delayedAtLimit => DelayAtLimit u (i.x s)
  | .protect r w n => Protected i s u d r w n
  | .damages => Connected (i.x s) ∧ DelayAtLimit u (i.x s) ∧
      h.facts.answerable = true ∧ h.facts.caused = true ∧ 0 < h.facts.loss
  | .penalty => Connected (i.x s) ∧ DelayAtLimit u (i.x s) ∧
      h.facts.answerable = true ∧ (h.facts.penaltyLaw = true ∨ h.facts.penaltyClause = true)
  | .other k a =>
      ⟨k,i.pact.bond s,a,.conflict⟩ ∉ h.measures ∧ ⟨k,i.pact.bond s,a,.no⟩ ∉ h.measures ∧
      Connected (i.x s) ∧ DelayAtLimit u (i.x s) ∧
      h.facts.answerable = true ∧ ⟨k,i.pact.bond s,a,.yes⟩ ∈ h.measures

theorem check_iff (i s u d h q) :
    check i s u d h q = some true ↔ Grounds i s u d h q := by
  cases q <;> simp [check,Grounds,due_iff,late_iff,creditor_iff,current_iff,delay_iff,
    damages_iff,penalty_iff,protection_iff,joined_iff,and_assoc]
  · intro _ _; rfl
  · rename_i k a
    by_cases yes : Special.mk k (i.pact.bond s) a .yes ∈ h.measures
    · simp [consistent,recorded,yes,and_assoc]
    · simp [recorded,yes]



def needsDate : Question → Bool
  | .protect .waiting _ _ | .creditorLate => false
  | _ => true

def enough (i : Input) (s : Side) (u : Basis) (q : Question) :=
  !needsDate q || u == .independent || (i.last s u).isSome

def Informed (i : Input) (s : Side) (u : Basis) (q : Question) :=
  needsDate q = false ∨ u = .independent ∨ ∃ m, LimitOf i s u m

theorem enough_iff (i s u q) : enough i s u q = true ↔ Informed i s u q := by
  simp only [enough,Informed,← last_iff]
  cases i.last s u <;> simp [or_assoc]

def ask (i : Input) (u : Basis) (d : Defence) (h : EvidenceOfLoss) (q : Question) :=
  (read i u).bind fun r =>
    if enough i r.side u q then check i r.side u d h q else none

theorem answer_iff (i u d h q v) :
    ask i u d h q = some v ↔
    ∃ r, Describes i u r ∧ Informed i r.side u q ∧ check i r.side u d h q = some v := by
  rw [ask,Option.bind_eq_some]
  apply exists_congr
  intro r
  rw [read_iff,← enough_iff]
  cases enough i r.side u q <;> simp

theorem ask_iff (i u d h q) :
    ask i u d h q = some true ↔
    ∃ s, Scope i s u ∧ Informed i s u q ∧ Grounds i s u d h q := by
  simp only [answer_iff,← read_iff,project_iff,check_iff]
  constructor
  · rintro ⟨r,⟨sc,_⟩,k,v⟩
    exact ⟨r.side,sc,k,v⟩
  · rintro ⟨s,sc,k,v⟩
    exact ⟨project i u s,⟨sc,rfl⟩,k,v⟩

theorem unavailable_iff (i u d h q) :
    ask i u d h q = none ↔
      ¬ ∃ r, Describes i u r ∧ Informed i r.side u q ∧ (check i r.side u d h q).isSome = true := by
  have ex (o : Option Bool) : o.isSome = true ↔ ∃ v, o = some v := by cases o <;> simp
  have no (o : Option Bool) : o = none ↔ ¬ ∃ v, o = some v := by cases o <;> simp
  rw [no]
  simp only [answer_iff,ex]
  apply not_congr
  constructor
  · rintro ⟨v,r,a,b,c⟩; exact ⟨r,a,b,v,c⟩
  · rintro ⟨r,a,b,v,c⟩; exact ⟨v,r,a,b,c⟩

theorem pastDate (i : Input) (s : Side) (u : Basis) (w : Way) (n : Nat) :
    Informed i s u (.protect .overdue w n) ∧ Past u (i.x s) ↔
      ∃ day, LimitOf i s u day ∧ day < i.now.day := by
  rw [← due_iff]
  constructor
  · rintro ⟨k,t⟩
    rcases k with k|rfl|⟨day,h⟩
    · contradiction
    · cases h : i.pact.last s with
      | none => rw [(noCall _ _ h).2.2.2] at t; contradiction
      | some day =>
        exact ⟨day,.inl h,(expired_iff i s .independent day (.inl h)).mp t⟩
    · exact ⟨day,h,(expired_iff i s u day h).mp t⟩
  · rintro ⟨day,h,t⟩
    exact ⟨.inr (.inr ⟨day,h⟩),(expired_iff _ _ _ _ h).mpr t⟩




theorem dayAndSize (i : Input) (s : Side) (u : Basis) (d : Defence)
    (h : EvidenceOfLoss) (w : Way) (n : Nat)
    (sc : Scope i s u) (m : Measured i s) (v : i.rate s = .uniform) :
    ask i u d h (.protect .overdue w n) = some true ↔
      (∃ day, LimitOf i s u day ∧ day < i.now.day) ∧
      i.change ≠ .excluded ∧
      (d = .absent ∨ ¬ (Mora (i.x s).advance ∧ i.noOtherWay = true)) ∧
      0 < n ∧ n * (i.pact.bond s).units ≤
        (i.portion s - i.paid s) * (i.pact.bond s.other).units ∧
      (i.paid s.other + n) * (i.pact.bond s).units ≤
        i.portion s * (i.pact.bond s.other).units := by
  have size : Within i s n ↔
      0 < n ∧ n * (i.pact.bond s).units ≤
        (i.portion s - i.paid s) * (i.pact.bond s.other).units ∧
      (i.paid s.other + n) * (i.pact.bond s).units ≤
        i.portion s * (i.pact.bond s.other).units := by
    simp only [Within,m,true_and,not_true,false_and,or_false,v,Ratio.weight,Ratio.den,
      Nat.mul_sub_right_distrib]
    by_cases a : 0 < n
    · have pos := Nat.mul_pos a m.2.2.1
      omega
    · simp [a]
  rw [ask_iff,← pastDate]
  constructor
  · rintro ⟨z,sz,k,⟨_,_,_,x,p⟩,t,y⟩
    have eq := Option.some.inj (((select_iff ..).mpr sz.1).symm.trans ((select_iff ..).mpr sc.1))
    subst z
    exact ⟨⟨k,t⟩,x,p,size.mp y⟩
  · rintro ⟨⟨k,t⟩,x,p,y⟩
    have lt : i.paid s < i.portion s := by
      have positive := Nat.mul_pos y.1 m.2.2.1
      apply Nat.lt_of_not_ge
      intro bad
      have q := y.2.1
      rw [Nat.sub_eq_zero_of_le bad,Nat.zero_mul] at q
      exact Nat.not_le.mpr positive q
    have counted : volume (i.x s).advance.claim i.now i.tape = i.paid s := by
      unfold Input.paid
      induction i.tape with
      | nil => rfl
      | cons y ys ih => rw [volume,volume,ih]; rfl
    have debt : Open (i.x s).advance :=
      ⟨sc.2.1.2.2.2.2.2.1,i.paid s,(received_iff ..).mp counted,lt⟩
    have tied := link i s sc.1
    exact ⟨s,sc,k,⟨tied.1,tied.2,debt,x,p⟩,t,size.mpr y⟩

end Dogma.FirstToAct
