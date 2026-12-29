import Dogma.TermsAcquiredAgain



set_option autoImplicit false
namespace Dogma.Cession.TermsAcquired.Again
open TermsAt Mail

variable {α : Type} [DecidableEq α]

def exerciseNow (f : Case) (xs : Sheet α) (r : Rules) (i : Option (Edit α))
    (test : α → Moment → Bool) (t : Moment) (d : Demand) :=
  (close f xs r i t).map fun (_,a,u) =>
    (u, decide (0<d.quantity) && exercise (Stop.tryAt test) t d {a with acquired:=u})

def Now (f : Case) (xs : Sheet α) (op : Option (Edit α)) (u : State)
    (test : α → Moment → Bool) (t : Moment) (d : Demand) :=
  0 < d.quantity ∧ d.byWhom=f.move.next ∧ d.against=f.initial.b.debtor ∧
  d.conduct=f.initial.b.conduct ∧ d.object=f.initial.b.object ∧
  d.quantity + u.toHolder + u.toOthers=f.initial.b.units ∧
  f.move.date.through t=true ∧ f.initial.terms.due.through t=true ∧
  ∀ x ∈ xs, Live f x → Stop.Effective x t → test (value op x) t = true

theorem now_iff {f : Case} {xs : Sheet α} {r : Rules} {i : Option (Edit α)} {t v a u op}
    (q : close f xs r i t=some (v,a,u)) (w : Instruction f xs i v op)
    (test : α → Moment → Bool) (d : Demand) :
    (decide (0<d.quantity) && exercise (Stop.tryAt test) t d {a with acquired:=u}) = true
      ↔ Now f xs op u test t d := by
  have h := ((close_iff ..).mp q).2.1
  have g := balance q
  have k : (d.quantity + u.toHolder + u.toOthers=f.initial.b.units) ↔
      u.current.b.units=d.quantity := by
    have := g.2.2.2.1
    omega
  simp only [exercise,usable,Now,Bool.and_eq_true,h.point,h.due,(inventory h w).1,
    Bond.matches,beq_iff_eq,and_assoc,List.all_eq_true,decide_eq_true_eq,k]
  rw [g.1]
  simp only [eq_comm (a := d.byWhom),eq_comm (a := d.against),
    eq_comm (a := d.conduct),eq_comm (a := d.object)]
  have trial (x : Clause α) :
      Stop.tryAt test ⟨value op x,x.stops⟩ t = true ↔
      (Stop.Effective x t → test (value op x) t = true) :=
    Stop.check_iff test {x with value := value op x} t
  repeat' (apply and_congr_right; intro _)
  constructor
  · intro ok x m g
    exact (trial x).mp (ok _ ((term_iff ..).mpr ⟨x,m,g,rfl⟩))
  · intro ok y m
    obtain ⟨x,q,g,rfl⟩ := (term_iff ..).mp m
    exact (trial x).mpr (ok x q g)


theorem read_iff (f : Case) (xs : Sheet α) (r : Rules) (i : Option (Edit α))
    (test : α → Moment → Bool) (t : Moment) (d : Demand) (u : State) (b : Bool) :
    exerciseNow f xs r i test t d=some (u,b) ↔
    ∃ v a op, Established r v ∧ Text f xs i v a ∧ Instruction f xs i v op ∧
      f.move.date.through t=true ∧ t.through f.asOf=true ∧
      Trace.Admissible (events f a.prior t) ∧ History f.box a.acquired (subsequent f t) u ∧
      (b=true ↔ Now f xs op u test t d) := by
  erw [exerciseNow,Option.map_eq_some]
  constructor
  · rintro ⟨⟨v,a,z⟩,k,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    obtain ⟨e,g,j,m,a1,a2⟩ := (close_iff ..).mp k
    obtain ⟨op,w,_⟩ := g.rows
    exact ⟨v,a,op,e,g,w,j,m,a1,a2,now_iff k w test d⟩
  rintro ⟨v,a,op,e,g,w,j,m,a1,a2,z⟩
  have q := (close_iff ..).mpr ⟨e,g,j,m,a1,a2⟩
  refine ⟨(v,a,u),q,Prod.ext rfl ?_⟩
  exact Bool.eq_iff_iff.mpr ((now_iff q w test d).trans z.symm)

end Dogma.Cession.TermsAcquired.Again
