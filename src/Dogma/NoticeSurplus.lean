import Dogma.OriginationObjection




set_option autoImplicit false
namespace Dogma.Personal.Alert.Arrangement.Source.Surplus
open Transfer Transfer.SuretyOutcome
open Secondary.Triangle (Money)



structure Facts (c : Cover) (birth : Moment) (ps : List Money) (ok : Evidence) (f : File) : Prop where
  names : Names c f
  complete : ok = .yes
  born : birth.through c.terms.due = true
  ordered : Trace.Admissible ps
  payments : ∀ e ∈ ps, birth.through e.time = true ∧ e.time.earlier f.stop = true ∧
    Qualifies c.original e
  called : f.p.called.earlier f.stop = true
  suit : f.p.suit.all (fun u => f.p.called.through u.2) = true
  positive : 0 < f.p.amount
  cover : 0 < cap c
  events : EventKeys.Unique (serials f ++ ps.map Item.uid)
  issues : EventKeys.Unique (f.issues.map Defect.id)
  papers : EventKeys.Unique (f.proof.map Paper.id)
  standard : f.agreement = false

def accepts (c : Cover) (birth : Moment) (ps : List Money) (ok : Evidence) (f : File) :=
  connected c f && ok == .yes && birth.through c.terms.due && Trace.ordered ps &&
  ps.all (fun e => birth.through e.time && e.time.earlier f.stop && c.original.direct e) &&
  f.p.called.earlier f.stop && f.p.suit.all (fun u => f.p.called.through u.2) &&
  decide (0 < f.p.amount ∧ 0 < cap c) &&
  EventKeys.distinct (serials f ++ ps.map Item.uid) &&
  EventKeys.distinct (f.issues.map Defect.id) && EventKeys.distinct (f.proof.map Paper.id) &&
  !f.agreement

theorem admissible (c birth ps ok f) :
    accepts c birth ps ok f = true ↔ Facts c birth ps ok f := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq, same, Trace.ordered_iff, List.all_eq_true,
    direct_iff, decide_eq_true_eq, EventKeys.distinct_iff, Bool.not_eq_true', and_assoc]
  constructor
  · rintro ⟨a,b,d,e,g,h,i,j,k,l,m,n,p⟩
    exact ⟨a,b,d,e,g,h,i,j,k,l,m,n,p⟩
  · rintro ⟨a,b,d,e,g,h,i,j,k,l,m,n,p⟩
    exact ⟨a,b,d,e,g,h,i,j,k,l,m,n,p⟩



structure Amount where
  left : Nat
  withinLimit : Nat
  extra : Nat
  deriving DecidableEq, Repr

def measure (c : Cover) (ps : List Money) (f : File) : Amount :=
  let lim := ceiling c ps f
  ⟨(balance c.original f.p.called ps).openAmount, min lim f.p.amount, f.p.amount - lim⟩

def Measured (c : Cover) (ps : List Money) (f : File) (m : Amount) :=
  ∃ n, Received c.original f.p.called ps n ∧ m.left = c.original.units - n ∧
    m.withinLimit ≤ cap c ∧ m.withinLimit ≤ m.left ∧
    m.withinLimit + m.extra = f.p.amount ∧
    (m.extra = 0 ∨ m.withinLimit = cap c ∨ m.withinLimit = m.left)

theorem measured (c ps f m) : measure c ps f = m ↔ Measured c ps f m := by
  cases m
  simp [measure, Measured, ← received_iff, ceiling, balance, settle]
  omega

def strictPart (ps : List Money) (f : File) :=
  ps.filter (fun e => e.time.earlier f.p.called)

def Apart (ps : List Money) (f : File) := ∀ e ∈ ps, e.time ≠ f.p.called

theorem noTie (c ps f) (h : Apart ps f) :
    measure c (strictPart ps f) f = measure c ps f := by
  have vol : volume c.original f.p.called (strictPart ps f) = volume c.original f.p.called ps := by
    induction ps with
    | nil => rfl
    | cons x xs ih =>
      have sep := h x (List.mem_cons_self ..)
      have tail := ih (fun e m => h e (List.mem_cons_of_mem _ m))
      unfold strictPart at *
      cases a : x.time.earlier f.p.called <;> simp [List.filter,a,volume,Moment.through,sep,tail]
  simp only [measure,ceiling,balance,vol]


theorem bounds (c ps f) :
    (measure c ps f).left ≤ (measure c (strictPart ps f) f).left ∧
    (measure c (strictPart ps f) f).extra ≤ (measure c ps f).extra := by
  have v : volume c.original f.p.called (strictPart ps f) ≤ volume c.original f.p.called ps := by
    unfold strictPart
    induction ps with
    | nil => exact Nat.le_refl _
    | cons e es ih =>
      cases h : e.time.earlier f.p.called <;> simp only [List.filter,h,if_true,
        Bool.false_eq_true,if_false,volume] <;> omega
  simp only [measure,ceiling,balance,settle]
  omega


structure Brief where
  prior : Amount
  inclusive : Amount
  canInform : Bool
  canJoin : Bool
  notified : Bool
  instruction : Instruction
  deriving DecidableEq, Repr

def brief (c : Cover) (ps : List Money) (f : File) (w : Basis) (v : View) : Brief :=
  ⟨measure c (strictPart ps f) f, measure c ps f,
    Information.can f.p f.stop .inform, Information.can f.p f.stop .bringIn,
    notice w (atPayment f).p f.stop f.letters f.joined, advice (report w v (atPayment f))⟩

def ask (c : Cover) (birth : Moment) (ps : List Money) (ok : Evidence)
    (f : File) (w : Basis) (v : View) : Option Brief :=
  if accepts c birth ps ok f then some (brief c ps f w v) else none

theorem ask_iff (c birth ps ok f w v b) :
    ask c birth ps ok f w v = some b ↔ Facts c birth ps ok f ∧ b = brief c ps f w v := by
  cases h : accepts c birth ps ok f <;> simp [ask, ← admissible, h, eq_comm]

theorem rejected (c birth ps ok f w v) :
    ask c birth ps ok f w v = none ↔ ¬ Facts c birth ps ok f := by
  cases h : accepts c birth ps ok f <;> simp [ask, ← admissible, h]

theorem foreign (c birth ps ok f w v)
    (h : f.p.obligation.debt ≠ c.original ∨ f.p.obligation.additional ≠ c.i.surety) :
    ask c birth ps ok f w v = none := by
  apply (rejected ..).mpr
  intro x
  obtain ⟨_,_,_,_,_,_,debt,who,_⟩ := x.names
  exact h.elim (· debt) (· who)

theorem sums {c birth ps ok f w v b} (h : ask c birth ps ok f w v = some b) :
    Measured c (strictPart ps f) f b.prior ∧ Measured c ps f b.inclusive ∧
    (Apart ps f → b.prior = b.inclusive) := by
  rw [((ask_iff ..).mp h).2]
  exact ⟨(measured ..).mp rfl, (measured ..).mp rfl, noTie c ps f⟩



theorem oldGate (c birth ps ok f) :
    announced c birth ps ok f = true ↔
      Facts c birth ps ok f ∧ Apart ps f ∧ (measure c ps f).extra = 0 := by
  rw [before]
  simp only [Open, ← received_iff, measure, ceiling]
  constructor
  · rintro ⟨a,b,d,e,g,h,i,j,k,⟨n,rfl,l⟩,m,p,q,r⟩
    refine ⟨⟨a,b,d,e,?_,h,i,j,Nat.lt_of_lt_of_le j k,m,p,q,r⟩,?_,?_⟩
    · exact fun x hx => ⟨(g x hx).1, (g x hx).2.1, (g x hx).2.2.2⟩
    · exact fun x hx => (g x hx).2.2.1
    · omega
  · rintro ⟨⟨a,b,d,e,g,h,i,j,_,m,p,q,r⟩,s,t⟩
    refine ⟨a,b,d,e,?_,h,i,j,by omega,⟨_,rfl,by omega⟩,m,p,q,r⟩
    exact fun x hx => ⟨(g x hx).1,(g x hx).2.1,s x hx,(g x hx).2.2⟩

theorem oldInquiry (c birth ps ok f w v r) :
    inquiry c birth ps ok f w v = some r ↔
      ∃ b, ask c birth ps ok f w v = some b ∧ Apart ps f ∧ b.inclusive.extra = 0 ∧
        r = b.instruction := by
  rw [request, ← before, oldGate]
  constructor
  · rintro ⟨⟨a,t,e⟩,rfl⟩
    exact ⟨_,(ask_iff ..).mpr ⟨a,rfl⟩,t,e,rfl⟩
  · rintro ⟨b,h,t,e,rfl⟩
    obtain ⟨a,rfl⟩ := (ask_iff ..).mp h
    exact ⟨⟨a,t,e⟩,rfl⟩

end Dogma.Personal.Alert.Arrangement.Source.Surplus
