import Dogma.SuretyOrder





set_option autoImplicit false
namespace Dogma.Personal.Period.Span
open Obligations Year Year.Ordered
inductive Original where
  | known | indefinite (ripeAt : Moment) | demand (ripeAt : Moment)
inductive Event where
  | step (x : Entry)
  | judgment (on : Moment)

structure Contract where
  data : Precise
  original : Original
  own : Option Nat

def bound (c : PerformanceTerm.Calendar) (v : Settings) (b : Contract) :=
  match b.original with
  | .known => b.own.getD (last c .due b.data.base)
  | .indefinite _ | .demand _ =>
    let two := c.lastDay (b.data.base.signed.afterYears 2)
    match b.own with
    | none => two
    | some d => if v.separateTwoYears then min d two else d

def starts (v : Settings) (b : Contract) :=
  match b.original with
  | .known => maturity b.data v.earlyEffective
  | .indefinite m | .demand m => m

def counts (c v) (strict : Bool) (b : Contract) (t : Nat) (x : Entry) :=
  party b.data.base x.act && x.act.kind==.suit &&
  (signing b.data).through (filed x) && ripe strict (starts v b) (filed x) &&
  decide (x.act.onDay≤bound c v b) && decide (x.act.onDay≤t)
def Court (c v strict) (b : Contract) (t : Nat) (x : Entry) :=
  x.act.security=b.data.base.security ∧ x.act.main=b.data.base.main ∧
  x.act.by_=b.data.base.holder ∧ x.act.against=b.data.base.surety ∧ x.act.kind=.suit ∧
  (signing b.data).through (filed x)=true ∧ ripe strict (starts v b) (filed x)=true ∧
  x.act.onDay≤bound c v b ∧ x.act.onDay≤t

def protects (c : PerformanceTerm.Calendar) (v : Settings) (strict : Bool) (b : Contract) (t : Nat) : Event → Bool
  | .step x => counts c v strict b t x
  | .judgment _ => false

def live (c) (v : Settings) (strict : Bool) (b : Contract) (xs : List Event) (t : Nat) :=
  decide ((signing b.data).day≤t) &&
  (v.pendingFixed || b.own.all fun d => decide (t<d)) &&
  (decide (t<bound c v b) || xs.any (protects c v strict b t))

theorem qualifying (c v u b t x) : counts c v u b t x=true ↔ Court c v u b t x := by
  simp [counts,Court,party,and_assoc]

theorem survives (c v u b xs t) : live c v u b xs t=true ↔
    (signing b.data).day≤t ∧ (v.pendingFixed=true ∨ ∀ d, b.own=some d → t<d) ∧
      (t<bound c v b ∨ ∃ x, Event.step x∈xs ∧ Court c v u b t x) := by
  have p : xs.any (protects c v u b t)=true ↔ ∃ x, Event.step x∈xs ∧ Court c v u b t x := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x,h,g⟩
      cases x with
      | step x => exact ⟨x,h,(qualifying ..).mp g⟩
      | judgment => cases g
    rintro ⟨x,h,g⟩
    exact ⟨_,h,(qualifying ..).mpr g⟩
  unfold live
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,p,and_assoc]
  cases b.own <;> simp [Option.all]

theorem year (c v u a xs t) :
    live c v u ⟨a,.known,none⟩ (xs.map Event.step) t =
    Year.Ordered.effective c .due v.earlyEffective u a xs t := by
  apply Bool.eq_iff_iff.mpr
  rw [survives,Year.Ordered.survives]
  simp [List.mem_map,signing,bound,starts,Court,Allowed]

theorem two (c v a m) :
    bound c v ⟨a,.demand m,none⟩=c.lastDay (a.base.signed.afterYears 2) ∧
    bound c v ⟨a,.indefinite m,none⟩=c.lastDay (a.base.signed.afterYears 2) := ⟨rfl,rfl⟩

theorem shorten (c v a m d) (via : v.separateTwoYears=true) :
    bound c v ⟨a,.demand m,some d⟩≠bound c {} ⟨a,.demand m,some d⟩ ↔
      c.lastDay (a.base.signed.afterYears 2)<d := by
  simp [bound,via];omega

theorem noRevival (c v u b xs t) (sg : (signing b.data).day≤t) (j : bound c v b≤t)
    (h : live c v u b xs t=false) (ys k) (le : t≤k)
    (future : ∀ x, Event.step x∈ys → x.act.kind=.suit → t<x.act.onDay) :
    live c v u b (xs++ys) k=false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,e,g|⟨x,a,w⟩⟩ := (survives ..).mp ok
  · omega
  obtain ⟨p,q,r,s,g,m,n,lim,_⟩ := w
  rcases Dogma.Joint.append.mp a with a|a
  · have first : v.pendingFixed=true ∨ ∀ d, b.own=some d → t<d :=
      e.imp_right (fun l d y => Nat.lt_of_le_of_lt le (l d y))
    have o := (survives c v u b xs t).mpr
      ⟨sg,first,.inr ⟨x,a,p,q,r,s,g,m,n,lim,Nat.le_trans lim j⟩⟩
    exact Bool.false_ne_true (h.symm.trans o)
  · exact Nat.not_lt.mpr (Nat.le_trans lim j) (future x a g)

theorem judgment (c v u b xs t s) :
    live c v u b (.judgment s::xs) t=live c v u b xs t := by rfl

end Dogma.Personal.Period.Span
