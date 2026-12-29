import Dogma.AstreinteOrder



set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act.Currency

def direct (r : Record) : Judgment :=
  let j := candidate r.x r.award
  {j with suit:={j.suit with completed:=r.delivered.map fun y => y.e.time}}

theorem admissible (p c r t) (h : Proper p c r t) :
    ordered p (direct r)=true ∧
    ((direct r).granted=true → authorized p c (direct r)=true) := by
  have k : alive (direct r).suit (direct r).date=true := by
    cases a : r.delivered with
    | none => simp [alive,direct,candidate,a,h.2.2.2.1,Option.all]
    | some y => simp [alive,direct,candidate,a,h.2.2.2.1,Option.all,(h.2.2.2.2.2.2.2 y a).1]
  have o : ordered p (direct r)=true := by
    have e := (existing ..).mpr h.1.1
    have l : alive r.x.case.suit r.x.case.date=true :=
      h.1.1.2.2.2.1.2.2.1
    change alive {r.x.case.suit with completed:=r.delivered.map fun y => y.e.time} r.x.case.date=true at k
    simp only [intact,ordered,direct,candidate,admits,mode,k,l] at e ⊢
    exact e
  refine ⟨o,fun g => ?_⟩
  have n : r.award≠0 := by simp [direct,candidate] at g;omega
  have a := (Choice.text ..).mpr h.1
  simp only [allowed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,n,false_or] at a
  have j := a.2.2
  simp only [authorized,Bool.and_eq_true] at j ⊢
  exact ⟨⟨⟨⟨⟨o,j.1.1.1.1.2⟩,j.1.1.1.2⟩,j.1.1.2⟩,j.1.2⟩,j.2⟩

theorem amount (p c r t) (h : Proper p c r t)
    (a : r.x.case.scale=.perDay) (f : finalAt r t=true) :
    due r t=charge p c (direct r) t.day := by
  by_cases n : r.award=0
  · simp [charge,direct,candidate,due,n]
  have y : (direct r).granted=true := by simp [direct,candidate];omega
  exact (comparableDay p c r t (direct r) h a f ((admissible p c r t h).2 y)
    y rfl rfl rfl h.2.2.2.1).1

theorem same (p c r t) (h : Proper p c r t)
    (a : r.x.case.scale=.perDay) (f : finalAt r t=true) :
    penaltyObligation p c (direct r) t.day=duty r t := by
  unfold penaltyObligation
  rw [←amount p c r t h a f]
  rfl

theorem included (b : Bond) (xs : Cash) (e : Item Delivery) (m : e∈xs)
    (k : b.direct e=true) : 0<volume b e.time xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [volume]
    rcases List.mem_cons.mp m with u|u
    · subst y
      have t : e.time.through e.time=true := by simp [Moment.through_iff]
      have n := ((direct_iff ..).mp k).2.2.2
      rw [if_pos ⟨t,k⟩]; omega
    · have v := ih u
      omega

theorem afterStart (p c r t xs z) (h : statement p c r t xs=some z)
    (a : r.x.case.scale=.perDay) (e : Item Delivery) (m : e∈xs)
    (k : e.time.through t=true) (d : (duty r t).direct e=true) :
    r.x.case.start<e.time.day := by
  have v := (timely h e m k ((direct_iff ..).mp d)).1
  have w := (late ..).mp (Nat.lt_of_lt_of_le (included _ xs e m d) v)
  have j : (endTime r e.time).day≤e.time.day := by
    cases b : r.delivered with
    | none => simp [endTime,b,Option.filter]
    | some y =>
      cases q : y.e.time.through e.time <;> simp [endTime,b,Option.filter,q]
      rw [Moment.through_iff] at q
      omega
  simp [a] at w
  omega

theorem preserve (b : Bond) (t : Moment) (s : Nat) (xs : Cash)
    (h : ∀ e∈xs,e.time.through t=true → b.direct e=true → s<e.time.day) :
    volume b t (xs.filter fun e => decide (s<e.time.day))=volume b t xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have q := ih (fun y a => h y (List.mem_cons_of_mem _ a))
    by_cases u : s<e.time.day
    · simp [List.filter,u,volume,q]
    have w : ¬(e.time.through t=true ∧ b.direct e=true) := fun g =>
      u (h e (List.mem_cons_self ..) g.1 g.2)
    simp [List.filter,u,volume,q,w]

theorem common (p c r t xs z) (h : statement p c r t xs=some z)
    (a : r.x.case.scale=.perDay) (f : finalAt r t=true) :
    collect p c (direct r) t xs=some z.openAmount := by
  obtain ⟨k,v,n,d,m⟩ := (Act.account ..).mp h
  obtain ⟨o,g⟩ := admissible p c r t k
  simp only [sound,Bool.and_eq_true] at v
  refine (Decree.actual ..).mpr ⟨(Trace.ordered_iff ..).mp v.1.1,o,k.2.1,g,?_⟩
  rw [same _ _ _ _ k a f,←amount _ _ _ _ k a f]
  change due r t-volume (duty r t) t (xs.filter fun e => decide (r.x.case.start<e.time.day))=_
  rw [preserve _ _ _ _ (afterStart _ _ _ _ _ _ h a),(received_iff ..).mpr d]
  unfold Balances at m
  omega
end Dogma.Redress.Nature.Choice.Act.Currency
