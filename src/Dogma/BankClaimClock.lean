import Dogma.GuaranteeDeskWhy
import Dogma.TriggerFaultGround


set_option autoImplicit false
namespace Dogma.Guarantee.Desk.Clock
def date (x : Case) (p : Call.Letter) : Option Moment :=
  match p.filingTime (policy x).deadline (.atMoment ⟨x.cut.day,x.cut.pos⟩) with
  | .ok (.atTime u) => some (Review.point u)
  | _ => none
def Certain (x : Case) (m : Moment) :=
  m.day < (doc x).last ∨ (m.day=(doc x).last ∧
    ∀ n, (policy x).lastOrdinal=some n → m.pos≤n)
theorem moment (x p) : timed x p=some true ↔ ∃ m, date x p=some m ∧ Certain x m := by
  unfold timed date
  cases p.filingTime (policy x).deadline (.atMoment ⟨x.cut.day,x.cut.pos⟩) with
  | error => simp
  | ok t => cases t <;> simp [Certain,Call.by_iff,Call.By,Review.point]
def later (a b : Moment) := if a.through b then b else a
theorem lower (z a b : Moment) :
    (later a b).through z=true ↔ a.through z=true ∧ b.through z=true := by
  unfold later
  split <;> simp only [Moment.through_iff] at * <;> omega
theorem oneOf (a b) : later a b=a ∨ later a b=b := by
  unfold later; split <;> simp
theorem identical (a b : Moment) (h : a.through b=true) (k : b.through a=true) : a=b := by
  cases a; cases b
  simp only [Moment.through_iff] at h k
  congr <;> omega
def latest (x : Case) (a : Moment) : List Call.Letter → Option Moment
  | [] => some a
  | p::ps => do
    let m ← date x p
    let n ← latest x a ps
    pure (later m n)
def Top (x : Case) (a : Moment) (ps : List Call.Letter) (t : Moment) :=
  a.through t=true ∧
    (∀ p ∈ ps, ∃ u, date x p=some u ∧ u.through t=true) ∧
    (t=a ∨ ∃ p ∈ ps, date x p=some t)
theorem below {x a ps t m} (h : Top x a ps t) (q : Top x a ps m) : t.through m=true := by
  rcases h.2.2 with rfl | ⟨p,k,e⟩
  · exact q.1
  obtain ⟨u,c,w⟩ := q.2.1 p k
  have eq := Option.some.inj (e.symm.trans c)
  exact eq.symm ▸ w
theorem top_iff (x a ps t) : latest x a ps=some t ↔ Top x a ps t := by
  induction ps generalizing t with
  | nil =>
    simp [latest,Top]
    constructor
    · rintro rfl; simp [Moment.through_iff]
    · exact fun h => h.2.symm
  | cons p ps ih =>
    have progress (u n) (e : date x p=some u) (q : Top x a ps n) :
        Top x a (p::ps) (later u n) := by
      have le := (lower (later u n) u n).mp (by simp [Moment.through_iff])
      refine ⟨?_,?_,?_⟩
      · have j := q.1
        have m := le.2
        simp only [Moment.through_iff] at *
        omega
      · intro r h
        rcases List.mem_cons.mp h with rfl|g
        · exact ⟨u,e,le.1⟩
        obtain ⟨v,b,c⟩ := q.2.1 r g
        refine ⟨v,b,?_⟩
        have m := le.2
        simp only [Moment.through_iff] at *
        omega
      · rcases oneOf u n with g|g
        · exact .inr ⟨p,by simp,g.symm ▸ e⟩
        rw [g]
        rcases q.2.2 with j|⟨r,b,c⟩
        · exact .inl j
        · exact .inr ⟨r,by simp [b],c⟩
    simp only [latest,bind,Option.bind_eq_some,pure,Option.pure_def,Option.some.injEq,ih]
    constructor
    · rintro ⟨u,e,n,h,rfl⟩
      exact progress u n e h
    · intro h
      obtain ⟨u,e,_⟩ := h.2.1 p (by simp)
      have defined : (latest x a ps).isSome=true := by
        have given : ∀ b ∈ ps, (date x b).isSome=true := by
          intro b z
          obtain ⟨d,v,_⟩ := h.2.1 b (by simp [z])
          simp [v]
        clear ih h progress
        induction ps with
        | nil => rfl
        | cons r rs ind =>
          have k := given r (by simp)
          have l := ind (fun b z => given b (by simp [z]))
          cases d : date x r with
          | none => simp [d] at k
          | some m =>
            cases y : latest x a rs with
            | none => simp [y] at l
            | some n => simp [latest,d,y]
      cases y : latest x a ps with
      | none => simp [y] at defined
      | some n =>
        have q := (ih n).mp y
        have full := progress u n e q
        exact ⟨u,e,n,q,identical _ _ (below full h) (below h full)⟩

def arrival (x : Case) :=
  if entry x && resolved x then (date x (main x)).bind (fun a => latest x a (extra x)) else none
def Current (x : Case) (t : Moment) :=
  entry x=true ∧ resolved x=true ∧
    (∀ p ∈ packets x, ∃ m, date x p=some m ∧ m.through t=true) ∧
    ∃ p ∈ packets x, date x p=some t
theorem latest_iff (x t) : arrival x=some t ↔ Current x t := by
  cases e : entry x <;> cases c : resolved x <;>
    simp [arrival,e,c,Current,Option.bind_eq_some,top_iff,Top,packets]
  cases date x (main x) with
  | none => simp
  | some m => simp [and_assoc,show t=m ↔ m=t from eq_comm]
end Dogma.Guarantee.Desk.Clock
