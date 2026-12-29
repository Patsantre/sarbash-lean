import Dogma.OptionalFiling




set_option autoImplicit false
namespace Dogma.Optional.Filing
open Alternative Time Demand

abbrev debt (f : File) := owes f.i.a f.i.z.backup
abbrev schedule (f : File) := f.parts.forDebt (debt f)

def order (f : File) (b : Tender) :=
  matchesStep f.i.a f.i.z.backup f.i.t f.i.a.d f.i.a.k b.start &&
    b.start.uid != b.offer.uid && b.offer.time.inside b.start.time f.i.t && b.sound

def Order (f : File) (b : Tender) :=
  Directed f.i b.start ∧ b.start.uid ≠ b.offer.uid ∧
  b.start.time.through b.offer.time = true ∧ b.offer.time.through f.i.t = true ∧
  b.sound = true

theorem order_iff (f b) : order f b = true ↔ Order f b := by
  simp [order,Order,Directed,at_iff,Moment.inside,and_assoc]

def Meets (f : File) (b : Tender) :=
  Order f b ∧ Instalments.Due f.parts (debt f) b.offer

def Countable (f : File) (b : Tender) :=
  Order f b ∧ ((Qualifies (debt f) b.offer ∧ b.offer.what.units = f.i.z.backup.units) ∨
    Instalments.Divisible (schedule f) b.offer)

abbrev Taken (f : File) (b : Tender) := Accepted f.i.a f.i.z f.i.t b

def part (f : File) : Option Instalments.Answer :=
  f.i.h.tender.bind fun b =>
    if order f b then some (Instalments.decidePart f.parts.threshold (schedule f) b.offer)
    else none

def due (r : Rule) (f : File) :=
  (proposal r f.i).restrict (f.i.h.tender.any fun b =>
    order f b && Instalments.mustTake f.parts (debt f) b.offer)

def received (f : File) :=
  f.i.h.tender.any fun b => order f b && Instalments.admissible (schedule f) b.offer &&
    took f.i.a f.i.z f.i.t b

def account (f : File) :=
  settle f.i.z.backup.units (if received f then
    (f.i.h.tender.map (fun b => b.offer.what.units)).getD 0 else 0)

theorem part_iff (f b) (k : f.i.h.tender = some b) :
    part f = some .mustAccept ↔ Meets f b ∧ b.offer.what.units < f.i.z.backup.units := by
  simp only [part,k,Option.bind]
  have eq : Instalments.mustTake f.parts (debt f) b.offer = true ↔
      (Qualifies (debt f) b.offer ∧ b.offer.what.units = f.i.z.backup.units) ∨
      Instalments.decidePart f.parts.threshold (schedule f) b.offer = .mustAccept := by
    simp [Instalments.mustTake,direct_iff,schedule,debt,owes]
  simp only [Meets,← Instalments.must_iff,eq,← order_iff]
  split
  · next h =>
    simp only [Option.some.injEq,h,true_and]
    constructor
    · intro d
      exact ⟨.inr d,((Instalments.required_iff ..).mp d).1.2.1⟩
    · rintro ⟨w,l⟩
      exact w.resolve_left (fun p => (Nat.ne_of_lt l) p.2)
  · next h => simp [h]

theorem due_iff (r f b) (k : f.i.h.tender = some b) :
    due r f = .yes ↔ Meets f b ∧ Window r f.i b.start := by
  rw [due,restrict_yes,linked_iff _ _ _ k,k]
  simp only [Option.any,Bool.and_eq_true,order_iff,Instalments.must_iff]
  exact ⟨fun ⟨⟨_,w⟩,m⟩ => ⟨m,w⟩,fun ⟨m,w⟩ => ⟨⟨m.1.1,w⟩,m⟩⟩

theorem due_priority (r f b) (k : f.i.h.tender = some b) :
    due r f = .priority ↔ Meets f b ∧
      ¬ Obstacle r f.i b.start Before ∧ Obstacle r f.i b.start Eq := by
  simp only [due,restrict_priority,proposal,k,Option.any,Bool.and_eq_true,
    order_iff,Instalments.must_iff,right_priority]
  exact ⟨fun ⟨⟨_,w⟩,m⟩ => ⟨m,w⟩,fun ⟨m,w⟩ => ⟨⟨m.1.1,w⟩,m⟩⟩

theorem due_no (r f b) (k : f.i.h.tender = some b) :
    due r f = .no ↔ ¬ Meets f b ∨
      (r = .deadline ∧ f.i.a.deadline.earlier b.start.time = true) ∨
      Obstacle r f.i b.start Before := by
  have n : (order f b && Instalments.mustTake f.parts (debt f) b.offer) = true ↔
      Meets f b := by simp [Meets,order_iff,Instalments.must_iff]
  by_cases m : Meets f b
  · simp [due,Verdict.restrict,proposal,k,Option.any,n.mpr m,right_no,m,m.1.1]
  · have t := Bool.eq_false_iff.mpr (mt n.mp m)
    simp [due,Verdict.restrict,k,Option.any,t,m]

theorem received_iff (f b) (k : f.i.h.tender = some b) :
    received f = true ↔ Countable f b ∧ Taken f b := by
  simp only [received,k,Option.any,Bool.and_eq_true,order_iff,Instalments.admissible_iff,
    took_iff]
  rfl

theorem countable (f b) (h : Meets f b) : Countable f b := by
  exact ⟨h.1,(Instalments.admissible_iff ..).mp
    (Instalments.realizable _ _ _ ((Instalments.must_iff ..).mpr h.2))⟩

theorem quantity (f b) (h : Countable f b) :
    Qualifies (debt f) b.offer ∧ 0 < b.offer.what.units ∧
    b.offer.what.units ≤ f.i.z.backup.units := by
  rcases h.2 with ⟨q,n⟩ | d
  · exact ⟨q,q.2.2.2,Nat.le_of_eq n⟩
  · exact ⟨d.1,d.1.2.2.2,Nat.le_of_lt d.2.1⟩

theorem account_iff (f b) (k : f.i.h.tender = some b) (a : Account) :
    account f = a ↔
      ((Countable f b ∧ Taken f b) ∧ Balances f.i.z.backup.units b.offer.what.units a) ∨
      (¬ (Countable f b ∧ Taken f b) ∧ Balances f.i.z.backup.units 0 a) := by
  rw [← received_iff _ _ k,account,k,settle_iff]
  cases received f <;> simp

theorem remaining (f b) (k : f.i.h.tender = some b) (h : received f = true) :
    (account f).credited = b.offer.what.units ∧
    (account f).openAmount + b.offer.what.units = f.i.z.backup.units ∧
    (account f).extra = 0 := by
  have l := (quantity _ _ ((received_iff _ _ k).mp h).1).2.2
  simp [account,h,k,settle,Nat.min_eq_right l,Nat.sub_add_cancel l,Nat.sub_eq_zero_of_le l]



theorem actual (f b) (k : f.i.h.tender = some b) (place : Nat) :
    account f = Instalments.actual (schedule f)
      ⟨b.offer,place,order f b && took f.i.a f.i.z f.i.t b⟩ f.i.t := by
  have equiv : (order f b && took f.i.a f.i.z f.i.t b &&
      Instalments.admissible (schedule f) b.offer) = received f := by
    simp [received,k,Option.any,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]
  simp only [Instalments.actual,equiv]
  cases g : received f
  · simp [account,g,balance,volume]; rfl
  · have c := ((received_iff _ _ k).mp g).1
    have d : (schedule f).debt.direct b.offer = true := (direct_iff ..).mpr (quantity _ _ c).1
    simp [account,g,k,balance,volume,c.1.2.2.2.1,d]
    rfl


theorem whole_iff (f b) (v : Valid f) :
    Corresponds f.i.a f.i.z f.i.t b ↔
      Meets f b ∧ b.offer.what.units = f.i.z.backup.units := by
  constructor
  · rintro ⟨_,s,u,l,t,q,d,n⟩
    exact ⟨⟨⟨s,u,l,t,q⟩,.inl ⟨d,n⟩⟩,n⟩
  · rintro ⟨m,n⟩
    obtain ⟨s,u,l,t,q⟩ := m.1
    exact ⟨(fits_iff ..).mp v.1.fitting,s,u,l,t,q,(quantity _ _ (countable _ _ m)).1,n⟩

theorem whole_received (f b) (v : Valid f) (k : f.i.h.tender = some b) :
    delivered f.i = true ↔ received f = true ∧ b.offer.what.units = f.i.z.backup.units := by
  rw [delivered_iff _ _ k,whole_iff _ _ v,received_iff _ _ k]
  constructor
  · rintro ⟨⟨m,n⟩,a⟩
    exact ⟨⟨countable _ _ m,a⟩,n⟩
  · rintro ⟨⟨c,a⟩,n⟩
    exact ⟨⟨⟨c.1,.inl ⟨(quantity _ _ c).1,n⟩⟩,n⟩,a⟩



theorem old_due (r f b) (v : Valid f) (k : f.i.h.tender = some b) :
    Demand.due r f.i = (due r f).restrict (b.offer.what.units == f.i.z.backup.units) := by
  have eq (x y : Verdict) (p : x = .yes ↔ y = .yes) (q : x = .priority ↔ y = .priority) :
      x = y := by cases x <;> cases y <;> simp_all
  apply eq
  · rw [Demand.due_iff _ _ _ k,whole_iff _ _ v,restrict_yes,due_iff _ _ _ k,beq_iff_eq]
    simp only [and_assoc,and_left_comm,and_comm]
  · rw [Demand.due_priority _ _ _ k,whole_iff _ _ v,restrict_priority,beq_iff_eq]
    simp only [due,restrict_priority,proposal,k,Option.any,Bool.and_eq_true,
      order_iff,Instalments.must_iff,Meets,and_assoc]

theorem gap_iff (r f b) (v : Valid f) (k : f.i.h.tender = some b) :
    (due r f = .yes ∧ Demand.due r f.i = .no) ↔
    part f = some .mustAccept ∧ Window r f.i b.start := by
  rw [old_due _ _ _ v k,part_iff _ _ k]
  constructor
  · rintro ⟨d,n⟩
    obtain ⟨m,w⟩ := (due_iff _ _ _ k).mp d
    have le := (quantity _ _ (countable _ _ m)).2.2
    have ne : b.offer.what.units ≠ f.i.z.backup.units := by
      intro e
      simp [Verdict.restrict,d,e] at n
    exact ⟨⟨m,Nat.lt_of_le_of_ne le ne⟩,w⟩
  · rintro ⟨⟨m,p⟩,w⟩
    exact ⟨(due_iff _ _ _ k).mpr ⟨m,w⟩,by simp [Verdict.restrict,Nat.ne_of_lt p]⟩



theorem paragraph_iff (r f b) (k : f.i.h.tender = some b)
    (short : b.offer.what.units < f.i.z.backup.units)
    (s : f.parts.sources = .paragraph) (a : f.parts.threshold = .ordinary) :
    due r f = .yes ↔ Order f b ∧ Window r f.i b.start ∧
      Qualifies (debt f) b.offer ∧ f.parts.separable = true ∧ f.parts.together = false ∧
      ∃ p ∈ f.parts.provisions, p.basis ≠ .act ∧ Instalments.Matches b.offer p := by
  have lt : b.offer.what.units < (debt f).units := short
  rw [due_iff _ _ _ k]
  simp [Meets,Instalments.Due,Instalments.Divisible,s,a,Instalments.Policy.forDebt,
    lt,Nat.ne_of_lt lt,and_assoc,and_comm,and_left_comm]

theorem old_receipt (r f b) (v : Valid f) (k : f.i.h.tender = some b) :
    performance r f.i = ((proposal r f.i).restrict (received f)).restrict
      (b.offer.what.units == f.i.z.backup.units) := by
  have a : delivered f.i = (received f && b.offer.what.units == f.i.z.backup.units) := by
    apply Bool.eq_iff_iff.mpr
    rw [whole_received _ _ v k,Bool.and_eq_true,beq_iff_eq]
  have e : performance r f.i = (proposal r f.i).restrict (delivered f.i) := by
    have l : delivered f.i = (correct f.i.a f.i.z f.i.t b && took f.i.a f.i.z f.i.t b) := by
      apply Bool.eq_iff_iff.mpr
      rw [delivered_iff _ _ k,Bool.and_eq_true,correct_iff,took_iff]
    rw [l]
    simp only [performance,Demand.due,acknowledged,k,Option.any]
    cases correct f.i.a f.i.z f.i.t b <;> cases took f.i.a f.i.z f.i.t b <;> rfl
  rw [e,a]
  cases received f <;> cases b.offer.what.units == f.i.z.backup.units <;> rfl

theorem independent (r : Rule) (f : File) (b : Tender) (e : Option Step) :
    let set := fun a => {f with i := {f.i with h := {f.i.h with
      tender := some {b with acceptance := a}}}}
    due r (set e) = due r (set b.acceptance) ∧
    part (set e) = part (set b.acceptance) := by
  cases r <;> exact ⟨rfl,rfl⟩

end Dogma.Optional.Filing
