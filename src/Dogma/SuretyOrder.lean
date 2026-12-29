import Dogma.SuretyCalendar
import Dogma.Liquidated


set_option autoImplicit false
namespace Dogma.Personal.Period.Year.Ordered
open Obligations

structure Precise where
  base : Case
  signPos : Nat
  duePos : Nat
  callPos : Nat

structure Entry where
  act : Act
  pos : Nat

def filed (x : Entry) : Moment := ⟨x.act.onDay,x.pos⟩
def signing (a : Precise) : Moment := ⟨a.base.signed.serial,a.signPos⟩
def maturity (a : Precise) (early : Bool) : Moment :=
  let due : Moment := ⟨a.base.due.serial,a.duePos⟩
  let call : Moment := ⟨a.base.acceleration.getD a.base.due.serial,a.callPos⟩
  if early && a.base.acceleration.isSome && call.earlier due then call else due

theorem dueDay (a early) : (maturity a early).day =
    (if early then min a.base.due.serial (a.base.acceleration.getD a.base.due.serial)
     else a.base.due.serial) := by
  cases h : a.base.acceleration <;> cases early <;>
    simp [maturity,h,Moment.before_iff] <;> split <;> simp <;> omega

theorem begins (a early) :
    firstDay early a.base=max (signing a).day (maturity a early).day := by
  rw [dueDay];rfl

def ripe (strict : Bool) (m t : Moment) := if strict then m.earlier t else m.through t
def counts (c : PerformanceTerm.Calendar) (v : Start) (early strict : Bool)
    (a : Precise) (t : Nat) (x : Entry) :=
  party a.base x.act && x.act.kind==.suit && (signing a).through (filed x) &&
    ripe strict (maturity a early) (filed x) &&
    decide (x.act.onDay ≤ last c v a.base) && decide (x.act.onDay≤t)

def Allowed (c v early strict) (a : Precise) (t : Nat) (x : Entry) :=
  x.act.security=a.base.security ∧ x.act.main=a.base.main ∧
  x.act.by_=a.base.holder ∧ x.act.against=a.base.surety ∧ x.act.kind=.suit ∧
  (signing a).through (filed x)=true ∧ ripe strict (maturity a early) (filed x)=true ∧
  x.act.onDay≤last c v a.base ∧ x.act.onDay≤t

theorem exactAct (c v early strict a t x) :
    counts c v early strict a t x=true ↔ Allowed c v early strict a t x := by
  simp [counts,party,Allowed,and_assoc]

theorem projects (c v early strict a t x) (h : Allowed c v early strict a t x) :
    Year.Filed c v early a.base t x.act := by
  obtain ⟨j,k,b,u,o,s,r,e,f⟩ := h
  refine ⟨j,k,b,u,o,?_,e,f⟩
  rw [begins]
  cases strict <;> simp [ripe,Moment.through_iff,Moment.before_iff,filed] at s r <;> omega

def Away (a : Precise) (early : Bool) (x : Entry) :=
  x.act.onDay ≠ (signing a).day ∧ x.act.onDay ≠ (maturity a early).day

theorem unambiguous (c v early strict a t x) (sep : Away a early x) :
    Allowed c v early strict a t x ↔ Year.Filed c v early a.base t x.act := by
  refine ⟨projects _ _ _ _ _ _ _,?_⟩
  rintro ⟨j,k,b,u,o,h,e,f⟩
  rw [begins] at h
  obtain ⟨d,p⟩ := sep
  refine ⟨j,k,b,u,o,?_,?_,e,f⟩
  · rw [Moment.through_iff];exact .inl (by simp [filed];omega)
  · cases strict <;> simp [ripe,Moment.through_iff,Moment.before_iff,filed] <;> omega

def effective (c v early strict) (a : Precise) (xs : List Entry) (t : Nat) :=
  decide (a.base.signed.serial≤t) &&
    (decide (t<last c v a.base) || xs.any (counts c v early strict a t))

theorem survives (c v early strict a xs t) : effective c v early strict a xs t=true ↔
    a.base.signed.serial≤t ∧ (t<last c v a.base ∨ ∃ x ∈ xs, Allowed c v early strict a t x) := by
  simp [effective,List.any_eq_true,exactAct]

theorem dayOnly (c v early strict a xs t) (h : effective c v early strict a xs t=true) :
    Year.effective c v early a.base (xs.map Entry.act) t=true := by
  rw [survives] at h
  rw [Year.survives]
  exact ⟨h.1,h.2.imp_right (fun ⟨x,m,r⟩ => ⟨x.act,List.mem_map.mpr ⟨x,m,rfl⟩,projects _ _ _ _ _ _ _ r⟩)⟩

theorem forget (c v early strict a xs t) (sep : ∀ x ∈ xs, Away a early x) :
    effective c v early strict a xs t=Year.effective c v early a.base (xs.map Entry.act) t := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨dayOnly _ _ _ _ _ _ _,?_⟩
  rw [Year.survives,survives]
  rintro ⟨s,d|⟨y,k,h⟩⟩
  · exact ⟨s,.inl d⟩
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp k
  exact ⟨s,.inr ⟨x,m,(unambiguous _ _ _ _ _ _ _ (sep x m)).mpr h⟩⟩

def bond (c : PerformanceTerm.Calendar) (v : Start) (early : Bool) (a : Precise) (closing : Nat) : End.Bond :=
  ⟨a.base.main,a.base.security,a.base.holder,a.base.surety,signing a,
    ⟨last c v a.base,closing⟩,maturity a early,1⟩
def demand (x : Entry) : End.Demand :=
  ⟨x.act.main,x.act.security,x.act.by_,x.act.against,filed x,.court,0,1⟩

theorem sameSuit (c v early a t x endPos)
    (room : x.act.onDay=last c v a.base → x.pos≤endPos)
    (closed : last c v a.base≤t) :
    counts c v early true a t x=true ↔
      x.act.kind=.suit ∧ End.addressed (bond c v early a endPos) (demand x)=true := by
  have k : x.act.onDay≤last c v a.base ∧ x.act.onDay≤t ↔
      (filed x).through ⟨last c v a.base,endPos⟩=true := by
    simp [Moment.through_iff,filed];omega
  rw [exactAct];unfold Allowed
  rw [k]
  simp [End.addressed,bond,demand,ripe,and_assoc,and_left_comm,and_comm]

end Dogma.Personal.Period.Year.Ordered
