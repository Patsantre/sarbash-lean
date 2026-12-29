import Dogma.NoticeRisk


set_option autoImplicit false
namespace Dogma.Cession.NoticeRisk.Subject
open Mail

structure Passing where
  r : Right
  m : Move
  cause : Basis
  permission : Bool
  deriving Repr, DecidableEq

def fromSale (x : Bank.Placement) : Passing :=
  ⟨x.r,x.m,(Bank.stage x).cause,Bank.allowed x⟩

def event (x : Passing) : Event := ⟨x.m,x.cause,some x.m.date⟩
def act (x : Passing) := change x.r (event x) x.m.date x.permission

def Ready (x : Passing) (t : Moment) :=
  (∃ s, Change x.r (event x) x.m.date x.permission s) ∧ x.m.date.earlier t = true

def inspect (x : Passing) (t : Moment) (f : Post) : Option Position := do
  let _ ← act x
  guard (x.m.date.earlier t && complete x.m t f)
  return position x.m t f

theorem inspect_iff (x t f z) : inspect x t f = some z ↔
    Ready x t ∧ Settled x.m t f ∧ position x.m t f = z := by
  have u (s) : Change x.r (event x) x.m.date x.permission s ↔ act x = some s :=
    (change_iff ..).symm
  cases h : act x <;>
    simp [inspect,Ready,u,h,guard,complete_iff,and_assoc]

theorem previous (x t f z) (h : NoticeRisk.inspect x t f = some z) :
    inspect (fromSale x) t f = some z := by
  obtain ⟨⟨⟨s,j⟩,e⟩,k,rfl⟩ := (NoticeRisk.inspect_iff ..).mp h
  have u := ((Bank.place_iff ..).mp j).2.2.2.2
  exact (inspect_iff ..).mpr ⟨⟨⟨s,u⟩,e⟩,k,rfl⟩

theorem risk_iff {x t f z} (ok : inspect x t f = some z) (p : Person) :
    z.bearer = some p ↔ p = x.m.next ∧ SilentAt x.m t f := by
  obtain ⟨_, _, rfl⟩ := (inspect_iff ..).mp ok
  rw [silent_iff]
  cases h : seen f.box t x.m <;> simp [position, h, eq_comm]

theorem removed_iff {x t f z} (ok : inspect x t f = some z) :
    z.bearer = none ↔ Prior x.m t f := by
  obtain ⟨_, ⟨_, _, h⟩, rfl⟩ := (inspect_iff ..).mp ok
  rw [prior_iff]
  rw [silent_iff, prior_iff] at h
  constructor
  · intro k
    exact h.resolve_left (fun u => by simp [position,u] at k)
  · intro k
    have y := Fiction.noticed (b:=f.box) (t:=t) (m:=x.m) k
    simp [position, y]

theorem defence_iff {x t f z} (ok : inspect x t f = some z) :
    (z.canWithhold = true ↔ ¬ Demand.OldLetter f.box t x.m ∧ ¬ Demand.Shown f.box t x.m) ∧
    (z.onLetter = some ⟨x.m,.mayAsk,true⟩ ↔
      Prior x.m t f ∧ ¬ Demand.OldLetter f.box t x.m ∧ ¬ Demand.Shown f.box t x.m) := by
  rw [← removed_iff ok]
  obtain ⟨_, _, rfl⟩ := (inspect_iff ..).mp ok
  refine ⟨WithoutLetter.delay .., ?_⟩
  cases g : seen f.box t x.m with
  | false => simp [position,g]
  | true =>
    have a := Demand.positions f.box t x.m g
    simp only [position,g,if_true, Option.some.injEq, true_and]
    constructor
    · intro e
      exact a.1.mp (congrArg Demand.Report.byAuthor e)
    · intro h
      have u := a.1.mpr h
      have v := a.2.2.2.mpr u
      have w : (Demand.decideAt f.box t x.m).move = x.m := rfl
      generalize Demand.decideAt f.box t x.m = r at w u v ⊢
      cases r
      simp_all

theorem prevention {x t f z who d} (ok : inspect x t f = some z)
    (timely : Timely x.m t who d) :
    ∃ w, inspect x t (add f x.m who d) = some w ∧ w.bearer = none := by
  obtain ⟨r,s,_⟩ := (inspect_iff ..).mp ok
  obtain ⟨a,b⟩ := notice s timely
  have e := (inspect_iff ..).mpr ⟨r,a,rfl⟩
  exact ⟨_,e,(removed_iff e).mpr b⟩


def effect (x : Passing) (f : Post) (y : Item Delivery) := do
  let z ← inspect x y.time f
  let e ← Fiction.onOld x.r x.m x.cause x.permission f.box y
  return (z,e)

theorem effect_iff (x f y z e) : effect x f y = some (z,e) ↔
    inspect x y.time f = some z ∧
    (∃ s, Change x.r (event x) x.m.date x.permission s ∧ s.prior.b.units = 0) ∧
    x.m.id ≠ y.uid ∧ Qualifies x.r.b y ∧ Mail.entry f.box (Fiction.opened x.r x.m) y = e := by
  have first :
      (∃ s, transfer (beginAt x.r) x.m x.cause x.permission = some s) ↔
      ∃ s, Change x.r (event x) x.m.date x.permission s ∧ s.prior.b.units = 0 := by
    constructor
    · rintro ⟨s,h⟩
      obtain ⟨k,q,g,_⟩ := (Mail.step_iff ..).mp h
      exact ⟨k,q,g⟩
    rintro ⟨s,u,w⟩
    exact ⟨_,(Mail.step_iff ..).mpr ⟨s,u,w,rfl⟩⟩
  simp only [effect,bind,Option.bind_eq_some,pure,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq, Fiction.record,first]
  constructor
  · rintro ⟨_,h,_,⟨u,i,_,k,_,_,g⟩,rfl,rfl⟩
    exact ⟨h,u,i,k,g⟩
  rintro ⟨h,u,i,k,g⟩
  obtain ⟨l,⟨_,q,n⟩,_⟩ := (inspect_iff ..).mp h
  exact ⟨_,h,e,⟨u,i,l.2,k,q,n.imp (silent_iff ..).mp (prior_iff ..).mp,g⟩,rfl,rfl⟩

end Dogma.Cession.NoticeRisk.Subject
