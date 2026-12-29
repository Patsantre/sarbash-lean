import Dogma.PenaltyPeriods





set_option autoImplicit false
namespace Dogma.Forfeit.Period
open Obligations.Penalty (Tariff)
def continuous (h : History) (w : Choice) (base : Nat) : Nat → Bool
  | 0 => true
  | n+1 => continuous h w base n && w (h.start+n) && (h.day (h.start+n)).base==base

def Whole (h : History) (w : Choice) (base n : Nat) :=
  ∀ d, h.start≤d → d<h.start+n → w d=true ∧ (h.day d).base=base
theorem days (h w base n) : continuous h w base n=true ↔ Whole h w base n := by
  induction n with
  | zero =>
    constructor
    · intro _ d a b; omega
    · intro; rfl
  | succ n ih =>
    simp only [continuous,Bool.and_eq_true,ih,beq_iff_eq,and_assoc]
    constructor
    · rintro ⟨a,b⟩ d lo hi
      by_cases k : d=h.start+n
      · subst d; exact b
      exact a d lo (by omega)
    · intro k
      exact ⟨fun d lo hi => k d lo (by omega),k (h.start+n) (by omega) (by omega)⟩

structure Condition where
  title : Title
  calendar : Calendar
  base : Nat

def valid (x : Condition) (h : History) (w : Choice) (n : Nat) :=
  x.title==h.title && x.title.cause==.delay &&
  x.title.chosen.tariff.fine==0 && decide (0<x.base) &&
  good h w n && continuous h w x.base n
def Fits (x : Condition) (h : History) (w : Choice) (n : Nat) :=
  x.title=h.title ∧ x.title.cause=.delay ∧
  x.title.chosen.tariff.fine=0 ∧ 0<x.base ∧ Matches h w n ∧ Whole h w x.base n
theorem valid_iff (x h w n) : valid x h w n=true ↔ Fits x h w n := by
  simp [valid,Fits,days,good_iff,and_assoc]

def gross (x : Condition) (k : Nat) := k*(x.base*x.title.chosen.tariff.dailyBps)
def charge (x : Condition) (k : Nat) :=
  let v := gross x k
  x.title.chosen.tariff.totalCap.elim v (fun t => min v (t*10000))
def assess (v : Use) (x : Condition) (h : History) (w : Choice) (n : Nat) :=
  if valid x h w n then some (charge x (count v x.calendar n)) else none

theorem formula (v x h w n z) : assess v x h w n=some z ↔
    Fits x h w n ∧ ∃ k, Charged v x.calendar n k ∧ charge x k=z := by
  cases e : valid x h w n <;> simp [assess,←earned,←valid_iff,e]

theorem lineTotal (h w b n) (p : Whole h w b n) :
    (totals h w n).baseSum=n*b := by
  induction n with
  | zero => simp [totals]
  | succ n ih =>
    have h₁ := p (h.start+n) (by omega) (by omega)
    have h₂ := ih (fun d lo hi => p d lo (by omega))
    simp [totals,line,h₁.1,h₁.2,h₂,Nat.succ_mul]

theorem previous (v x h w n) (p : Fits x h w n) (u : x.calendar=day) :
    assess v x h w n=bill h w n := by
  have ok := (valid_iff ..).mpr p
  obtain ⟨a,_,b,_,g,q⟩ := p
  have fine : h.title.chosen.tariff.fine=0 := a ▸ b
  simp only [assess,ok,if_true,bill,(good_iff ..).mpr g,u,oneDay]
  have d := lineTotal _ _ _ _ q
  unfold due charge gross
  rw [a]
  cases n with
  | zero =>
    cases e : h.title.chosen.tariff.totalCap <;> simp [totals,e,Option.elim]
  | succ n =>
    have y := (occurred ..).mpr (show ∃ i, h.start≤i ∧ i<h.start+(n+1) ∧ w i=true from
      ⟨h.start,by omega,by omega,(q _ (by omega) (by omega)).1⟩)
    simp [y,Tariff.scaledAt,d,fine,Nat.mul_assoc]

theorem increase (x k l) (h : k≤l) : charge x k<charge x l ↔
    k<l ∧ 0<x.base*x.title.chosen.tariff.dailyBps ∧
      ∀ t, x.title.chosen.tariff.totalCap=some t → gross x k<t*10000 := by
  have step : gross x k<gross x l ↔ k<l ∧ 0<x.base*x.title.chosen.tariff.dailyBps := by
    unfold gross
    constructor
    · intro e
      refine ⟨?_,?_⟩
      · by_cases g : k=l
        · subst k; exact False.elim (Nat.lt_irrefl _ e)
        omega
      · apply Nat.pos_of_ne_zero
        intro z; simp [z] at e
    · exact fun e => Nat.mul_lt_mul_of_pos_right e.1 e.2
  cases e : x.title.chosen.tariff.totalCap with
  | none => simpa [charge,e,Option.elim] using step
  | some t =>
    have m : min (gross x k) (t*10000)<min (gross x l) (t*10000) ↔
        gross x k<gross x l ∧ gross x k<t*10000 := by omega
    simpa [charge,e,Option.elim,and_assoc,step] using m

theorem growth (v x n m) (h : n≤m) :
    charge x (count v x.calendar n)<charge x (count v x.calendar m) ↔
    count v x.calendar n<count v x.calendar m ∧ 0<x.base*x.title.chosen.tariff.dailyBps ∧
    ∀ t, x.title.chosen.tariff.totalCap=some t →
      gross x (count v x.calendar n)<t*10000 :=
  increase _ _ _ (monotone _ _ _ _ h)

end Dogma.Forfeit.Period
