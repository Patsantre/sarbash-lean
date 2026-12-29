import Dogma.TermsAcquiredPassage


set_option autoImplicit false
namespace Dogma.Cession.TermsAcquired.Quantity
open TermsAt Mail
open Again (events subsequent reaches keep branch Now)
variable {α : Type} [DecidableEq α]

def close (f : Case) (xs : Sheet α) (r : Rules) (i : Option (Edit α)) (t : Moment) := do
  let (v,a) ← choose f xs r i
  if f.move.date.through t && t.through f.asOf then
    let u ← Mail.review f.initial f.box t (events f a.prior t)
    some (v,a,u)
  else none

theorem close_iff (f : Case) (xs : Sheet α) (r : Rules) (i : Option (Edit α)) (t v a u) :
    close f xs r i t=some (v,a,u) ↔
      Established r v ∧ Text f xs i v a ∧ f.move.date.through t=true ∧
      t.through f.asOf=true ∧ Trace.Admissible (events f a.prior t) ∧
      History f.box a.acquired (subsequent f t) u := by
  simp only [close,bind,Option.bind_eq_some,branch,Bool.and_eq_true,
    Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨v,a⟩,j,⟨d,e⟩,z,h,rfl,rfl,rfl⟩
    obtain ⟨g,m⟩ := (choose_iff ..).mp j
    exact ⟨g,m,d,e,(history ((ledger_iff ..).mpr ⟨m.facts,m.shift⟩) d _).mp h⟩
  rintro ⟨g,m,d,e,h⟩
  exact ⟨(v,a),(choose_iff ..).mpr ⟨g,m⟩,⟨d,e⟩,u,
    (history ((ledger_iff ..).mpr ⟨m.facts,m.shift⟩) d _).mpr h,rfl,rfl,rfl⟩

theorem balance {f : Case} {xs : Sheet α} {r : Rules} {i : Option (Edit α)} {t v a u}
    (h : close f xs r i t=some (v,a,u)) :
    u.current={f.initial with b:={f.initial.b with creditor:=f.move.next,units:=u.current.b.units}} ∧
    u.history=[f.move] ∧ u.current.b.units ≤ a.acquired.current.b.units ∧
    u.current.b.units+u.toHolder+u.toOthers=f.initial.b.units ∧
    u.toHolder+u.toOthers+u.ineffective=Mail.cash (events f a.prior t) := by
  obtain ⟨_,m,d,_,x,y⟩ := (close_iff ..).mp h
  have k := (ledger_iff ..).mpr ⟨m.facts,m.shift⟩
  have q := (history k d u).mpr ⟨x,y⟩
  have c := Mail.no_duplicate _ _ _ _ _ q
  rw [reaches d] at c
  have p := carried k
  obtain ⟨n,l,j⟩ := keep f.box t (f.payments.filter (fun p => f.move.date.earlier p.time))
    a.acquired u y
  rw [p.2.1] at n
  exact ⟨n,j.trans p.1,l,c.1,c.2.1⟩

def exerciseNow (f : Case) (xs : Sheet α) (r : Rules) (i : Option (Edit α))
    (test : α → Moment → Bool) (t : Moment) (d : Demand) :=
  (close f xs r i t).map fun (_,a,u) =>
    (u, decide (0<d.quantity) && exercise (Stop.tryAt test) t d {a with acquired:=u})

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
  obtain ⟨a',j,k'⟩ := h.rows
  have edit : a' = op := Option.some.inj (((resolve_iff ..).mpr j).symm.trans
      ((resolve_iff ..).mpr w))
  subst a'
  simp only [exercise,usable,Now,Bool.and_eq_true,h.point,h.due,← (roll_iff ..).mpr k',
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


theorem moneyNow (f : Case) (xs : Sheet α) (r : Rules) (i : Option (Edit α))
    (test : α → Moment → Bool) (t : Moment) (d : Demand)
    (h : onMoney f.initial.b = true) :
    exerciseNow f xs r i test t d = Again.exerciseNow f xs r i test t d := by
  simp only [exerciseNow,Again.exerciseNow,close,Again.close,moneyChoice f xs r i h]
  <;> rfl

end Dogma.Cession.TermsAcquired.Quantity
