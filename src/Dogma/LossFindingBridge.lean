import Dogma.LossFindingAmounts



set_option autoImplicit false
namespace Dogma.Plural.LossFinding
open ShareBack ShareBack.Fraction ShareBack.Fraction.Insolvent

def ofCase (d : Case) (c : Moment) : Request := ⟨d.origin,d.openFor,d.endRecord.when,c⟩

theorem rational {d c s m} (h : Grounds m (ofCase d c) s)
    (closed : Rational.Closed d c s.seen) (p : Person) :
    check m (ofCase d c) s p = Rational.check d c s.seen p := by
  rw [check,Rational.check,(ready_iff ..).mpr h,(Rational.exact ..).mpr closed]
  rfl

def ofFile (d : LossFile) (t : Moment) : Request :=
  ⟨⟨d.debt,d.main,d.arises,d.events,d.expense,.ordinary⟩,d.failed,d.finalAt,t⟩

theorem oldPaid (d t p) :
    LossFile.paid d t p t = back (ofFile d t) p :=
  snapshotPaid (ofFile d t).origin p t t (by simp [Moment.through])

theorem oldPrior {d t m s} (g : Grounds m (ofFile d t) s) (p) :
    d.paid t p d.finalAt = prior (ofFile d t) p :=
  snapshotPaid (ofFile d t).origin p d.finalAt t g.byCut

private theorem twice (es : List Passive.Step) (k : Deal) (u t : Moment)
    (le : u.through t = true) :
    Trace.snapshot (Trace.snapshot es k t) k u = Trace.snapshot es k u := by
  unfold Trace.snapshot
  induction es with
  | nil => rfl
  | cons e es ih =>
    have key : e.time.through u = true → e.time.through t = true := by
      simp only [Moment.through_iff] at le ⊢
      omega
    by_cases d : e.deal = k
    · cases z : e.time.through u
      · cases a : e.time.through t <;> simp [List.filter,d,z,a,ih]
      · simp [List.filter,d,z,key z,ih]
    have diff : (e.deal == k) = false := Bool.eq_false_iff.mpr (fun h => d ((beq_iff_eq ..).mp h))
    simp [List.filter,diff,ih]

private theorem restricted {d t m s} (g : Grounds m (ofFile d t) s) :
    Basis { (ofFile d t).origin with steps := d.rows t } := by
  have l : d.arises.earlier d.finalAt = true := g.later
  have b : d.finalAt.through t = true := g.byCut
  have z : d.arises.through t = true := by
    simp only [Moment.before_iff,Moment.through_iff] at l b ⊢
    omega
  have k : Basis (ofFile d t).origin := g.opening.basis
  obtain ⟨ord,ok,mem,full,one,ex,term⟩ := k
  simp only [Basis,ofFile,LossFile.rows,localSteps,twice _ _ _ _ z]
  exact ⟨Trace.ordered_subset ord _,ok,mem,full,one,ex,term⟩

private theorem clean {m r s} (g : Grounds m r s) (q : Person)
    (mem : q ∈ ids r.origin) (ne : q ≠ r.origin.payer) :
    cleanBefore r.origin.b.file r.origin.payer q r.origin.t
      (localSteps r.origin.b r.cut r.origin.steps) = true := by
  rw [cleanBefore,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.any_eq_true]
  rintro ⟨e,h,k⟩
  have no := g.opening.clean e ((Trace.snapshot_iff ..).mp h).1
  cases a : e.what.act <;> simp [a,and_assoc] at k
  obtain ⟨tm,de,ky,rfl,rfl,_,pos⟩ := k
  have yes := (Contract.occurred ..).mpr
    ⟨tm,de,ky,_,_,_,_,a,mem,g.opening.basis.2.2.1,ne,pos⟩
  rw [yes] at no
  contradiction

private theorem uniform (xs : Table) (q u : Nat) (mem : (q,u) ∈ xs)
    (same : ∀ v, (q,v) ∈ xs → v = u) : find xs q = some u := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨p,n⟩ := x
    rw [find]
    split
    · next eq => subst p; exact congrArg some (same n (.head _))
    · next ne =>
      exact ih ((List.mem_cons.mp mem).resolve_left (fun e => ne (Prod.mk.inj e).1.symm))
        (fun v h => same v (.tail _ h))

private theorem constantRow {ps : List Person} {q u v : Nat}
    (h : (q,v) ∈ equalTable ps u) : v = u := by
  obtain ⟨_,_,a⟩ := List.mem_map.mp h
  exact (Prod.mk.inj a).2.symm

private theorem former {d t m s u} (g : Grounds m (ofFile d t) s)
    (integer : (share (ofFile d t).origin).integer = some u)
    (q : Person) (mem : q ∈ ids (ofFile d t).origin) (ne : q ≠ d.main) :
    d.atFailure t q = some (settle u (prior (ofFile d t) q)) := by
  let f := { (ofFile d t).origin with steps := d.rows t }
  have o := (Fraction.old f (restricted g) _).mpr ⟨u,integer,rfl⟩
  have b : d.arises.earlier d.finalAt = true := g.later
  have time : d.arises.through d.finalAt = true := by simp [Moment.through,b]
  rw [LossFile.atFailure,account_iff]
  refine ⟨rfl,⟨time,clean g q mem ne⟩,_,u,o,?_,?_⟩
  · apply uniform
    · exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q,mem,rfl⟩,(bne_iff_ne ..).mpr ne⟩
    intro v h
    exact constantRow (List.mem_filter.mp h).1
  · apply (settle_iff ..).mp
    exact congrArg (settle u) (oldPrior g q)

private theorem oldReady {d t m s} (u : Target m (ofFile d t) s d.remains)
    (yes : d.known = .yes) : d.ready t = true := by
  have g := u.grounds
  have eq : d.paid t d.failed t = d.paid t d.failed d.finalAt := by
    rw [oldPaid,oldPrior g]
    exact g.stable
  simp only [LossFile.ready,Bool.and_eq_true,Foreign.money_iff,beq_iff_eq,bne_iff_ne,and_assoc]
  exact ⟨g.opening.money,g.later,g.byCut,yes,u.remaining,u.other,eq⟩

def integralBalance (r : Request) (p : Person) (u v : Nat) : LossBalance :=
  ⟨settle u (prior r p),settle u (returned r),v,u+v,settle (u+v) (back r p)⟩

theorem integral {d t m s u v} (h : Target m (ofFile d t) s d.remains)
    (yes : d.known = .yes)
    (a : (share (ofFile d t).origin).integer = some u)
    (b : (increase (ofFile d t)).integer = some v) :
    d.payable t = some (integralBalance (ofFile d t) d.remains u v) := by
  let r := ofFile d t
  have g := h.grounds
  have size : u * num r = face r := ((integer_iff ..).mp a).2
  have n : 0 < num r := ((integer_iff ..).mp a).1
  have le (x : Nat) (k : x * num r ≤ face r) : x ≤ u := by
    rw [← size] at k
    exact Nat.le_of_not_gt (fun z => (Nat.not_lt.mpr k) (Nat.mul_lt_mul_of_pos_right z n))
  have x := le (returned r) (Nat.le_of_lt g.short)
  have y := le (prior r d.remains) h.priorBound
  let zs := equalTable (ids r.origin) u
  have splitTable : allocation d.debt.file .payers none = some zs := by
    have c := computed (ids r.origin) u
    exact (allocation_iff ..).mpr
      ⟨⟨g.opening.basis.2.1.1,c.1,c.2.trans size⟩,.inr ⟨rfl,u,size,rfl⟩⟩
  have add : supplement zs d.main (failureOf r) = some v :=
    (Risk.supplement_iff (good g) a v).mpr b
  have data : d.data (settle u (returned r)) = failureOf r := by
    simp only [LossFile.data,settle,Nat.min_eq_right x]
    rfl
  apply (LossFile.calculateBalance ..).mpr
  simp only [integralBalance]
  refine ⟨oldReady h yes,former g a _ h.member h.other,?_,Nat.sub_eq_zero_of_le y,
    Nat.sub_eq_zero_of_le x,?_,?_⟩
  · have j := former g a _ g.member g.other
    rw [← g.stable] at j
    exact j
  · rw [data]
    let us := others d.main (plus v (others r.debtor zs))
    have kept : survive zs d.main (failureOf r) = some us := by rw [survive,add];rfl
    refine ⟨zs,splitTable,add,us,kept,?_⟩
    have rows := recover zs d.main (failureOf r) v add d.remains
    simp only [kept,Option.getD] at rows
    apply uniform
    · exact (rows _).mpr ⟨h.other,h.remaining,u,List.mem_map.mpr ⟨_,h.member,rfl⟩,rfl⟩
    intro w mem
    obtain ⟨_,_,k,j,eq⟩ := (rows _).mp mem
    rw [←eq,constantRow j]
  · rw [oldPaid]
    exact (settle_iff ..).mp rfl



theorem payable_iff {d t m s} (h : Target m (ofFile d t) s d.remains) (w) :
    d.payable t = some w ↔ d.known = .yes ∧ ∃ u v,
    (share (ofFile d t).origin).integer = some u ∧
    (increase (ofFile d t)).integer = some v ∧
    w = integralBalance (ofFile d t) d.remains u v := by
  constructor
  · intro old
    obtain ⟨ready,_,_,_,_,⟨zs,tab,supp,_⟩,_⟩ := (LossFile.calculateBalance ..).mp old
    simp only [LossFile.ready,Bool.and_eq_true,beq_iff_eq,and_assoc] at ready
    have yes := ready.2.2.2.1
    obtain ⟨_,alt⟩ := (allocation_iff ..).mp tab
    rcases alt with wrong|⟨_,u,eq,rfl⟩
    · contradiction
    have a : (share (ofFile d t).origin).integer = some u :=
      (integer_iff ..).mpr ⟨(total _ h.grounds.opening.basis).1,eq⟩
    have paid := (LossFile.paidOnce _ _ _ old).2.1.trans (oldPaid d t d.failed)
    have key : d.data w.failed = failureOf (ofFile d t) := by
      rw [LossFile.data,paid]
      rfl
    rw [key] at supp
    have b := (Risk.supplement_iff (good h.grounds) a w.increment).mp supp
    exact ⟨yes,u,w.increment,a,b,Option.some.inj (old.symm.trans (integral h yes a b))⟩
  rintro ⟨yes,u,v,a,b,rfl⟩
  exact integral h yes a b

private theorem scaled (a b n : Nat) :
    settle (a*n) (b*n) =
      ⟨(settle a b).credited*n,(settle a b).openAmount*n,(settle a b).extra*n⟩ := by
  simp only [settle,Nat.mul_sub_right_distrib]
  rcases Nat.le_total a b with k|k
  · rw [Nat.min_eq_left k,Nat.min_eq_left (Nat.mul_le_mul_right n k)]
  · rw [Nat.min_eq_right k,Nat.min_eq_right (Nat.mul_le_mul_right n k)]



theorem agreement {d t m s w l}
    (h : check m (ofFile d t) s d.remains = some l) (k : d.payable t = some w) :
    (increase (ofFile d t)).integer = some w.increment ∧
    l.gone.integer = some w.failed.openAmount ∧ l.whole.integer = some w.newTotal ∧
    (Rational.remains l).integer = some w.claim.openAmount ∧
    l.parts.credited = w.claim.credited * l.whole.count ∧
    l.parts.extra = w.claim.extra * l.whole.count := by
  have f := (check_iff ..).mp h
  have g := f.eligible.grounds
  obtain ⟨_,u,v,i,j,rfl⟩ := (payable_iff f.eligible _).mp k
  have a := numbers g
  have wholeEq : l.whole = whole (ofFile d t) := equalRatio
    (Nat.add_right_cancel (f.total.trans a.conservation.symm))
    (Nat.add_right_cancel (f.count.trans a.remaining.symm))
  have inc : l.whole.integer = some (u+v) := by
    rw [wholeEq]
    exact Risk.increase (good g) i j
  obtain ⟨n,mul⟩ := (integer_iff ..).mp inc
  have paid := (settle_iff ..).mpr f.payments
  rw [←mul,scaled] at paid
  refine ⟨j,?_,inc,(integer_iff ..).mpr ⟨n,?_⟩,?_,?_⟩
  · have old : u * num (ofFile d t) = face (ofFile d t) := ((integer_iff ..).mp i).2
    apply (integer_iff ..).mpr
    rw [f.lossCount]
    refine ⟨((integer_iff ..).mp i).1,?_⟩
    change (u - returned (ofFile d t)) * num (ofFile d t) = _
    rw [Nat.mul_sub_right_distrib,old,← f.loss,Nat.add_sub_cancel]
  · exact congrArg Account.openAmount paid
  · exact (congrArg Account.credited paid).symm
  · exact (congrArg Account.extra paid).symm

end Dogma.Plural.LossFinding
