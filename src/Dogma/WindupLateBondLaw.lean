import Dogma.WindupLateBondReview
set_option autoImplicit false
namespace Dogma.Windup.Duty.LateBond

variable {x y : Packet} {c s t u : Moment} {g j : Grant}

theorem refusal_iff (x : Packet) (c s : Moment) (g : Grant) :
    read x c s g = none ↔ ¬ Admissible x c s := by
  simp [read, valid_iff]



theorem debtor (k : Admissible x c s) (g : Grant) :
    (read x c s g).map Report.account = inspect (posted x c) c s x.debt := by
  obtain ⟨a,m,_⟩ := postedFacts k
  rw [read, if_pos ((valid_iff ..).mpr k), (inspect_iff ..).mpr ⟨a,m,(row_eq a m _).mp rfl⟩]
  rfl




theorem beforeCredit (k : Admissible x c s) (g : Grant)
    (early : c.earlier (posting x) = true) :
    (read x c s g).map Report.account = some ⟨0,x.debt.units,some x.debt⟩ ∧
    (read x c s g).map Report.account =
      inspect {x.sheet with acts := []} c s x.debt := by
  have future : ¬ (posting x).through c = true := by
    simp only [Moment.before_iff, Moment.through_iff] at early ⊢
    omega
  rw [debtor k, posted, if_neg future]
  exact ⟨beforeFirst (f := {x.sheet with acts := []}) (c := c) (s := s)
    k.raw.started k.during rfl _ k.debt,rfl⟩

theorem independent (x : Packet) (c s : Moment) (g j : Grant) :
    (read x c s g).map (fun r => (r.account,r.creditedAt)) =
    (read x c s j).map (fun r => (r.account,r.creditedAt)) := by
  unfold read
  split <;> rfl

theorem credit_iff (x : Packet) (c s : Moment) (g : Grant) (t : Moment) :
    (read x c s g).bind Report.creditedAt = some t ↔
      Admissible x c s ∧ Counts x c ∧ posting x = t := by
  by_cases k : Admissible x c s
  · simp [read, valid_iff, k, report, positive_iff k]
  simp [read, valid_iff, k]


theorem amount_iff (x : Packet) (c s : Moment) (g : Grant) :
    (read x c s g).map (fun r => r.account.paid) = some x.pay.what.units ↔
    Admissible x c s ∧ Counts x c := by
  by_cases k : Admissible x c s
  · rw [read, if_pos ((valid_iff ..).mpr k)]
    change some (row (posted x c) c x.debt).paid = some x.pay.what.units ↔ _
    have pos := k.direct.2.2.2
    rcases ((settled_iff k _).mp rfl).1 with ⟨a,e⟩ | ⟨a,e⟩ <;>
      simp [a,e,k,Nat.ne_of_lt pos]
  simp [read,valid_iff,k]



theorem zero_iff (k : Admissible x c s) (g : Grant)
    (right : x.target = x.debt) (seen : x.pay.time.through c = true) :
    (read x c s g).map (fun r => r.account.paid) = some 0 ↔ Held x c := by
  rw [read, if_pos ((valid_iff ..).mpr k)]
  change some (row (posted x c) c x.debt).paid = some 0 ↔ _
  have zero (n : Nat) : n = 0 ↔ ¬ 0 < n := by omega
  rw [Option.some.injEq, zero, positive_iff k]
  simp [Counts, right, seen]

theorem uniqueDebt {p q : Moment}
    (same : x.target = y.target)
    (a : (read x c s g).bind Report.creditedAt = some p)
    (b : (read y t u j).bind Report.creditedAt = some q) : x.debt = y.debt :=
  ((credit_iff ..).mp a).2.1.1.symm.trans
    (same.trans ((credit_iff ..).mp b).2.1.1)




theorem oneSheet {p q : Moment} (same : x.sheet = y.sheet)
    (a : (read x c s g).bind Report.creditedAt = some p)
    (b : (read y t u j).bind Report.creditedAt = some q) : x.debt = y.debt := by
  obtain ⟨k,⟨h,_⟩,_⟩ := (credit_iff ..).mp a
  obtain ⟨l,⟨m,_⟩,_⟩ := (credit_iff ..).mp b
  have payEq : x.pay = y.pay := by
    have e := k.one.symm.trans ((congrArg Sheet.acts same).trans l.one)
    exact (List.cons.inj e).1
  have left := (target_iff k).mpr h
  have right := (target_iff l).mpr m
  rw [payEq] at left
  exact sameKey k.raw.started.2.2.2.2.2.2.2.1 k.debt (by rw [same]; exact l.debt)
    (left.2.1.symm.trans right.2.1)

theorem answer_iff (x : Packet) (c s : Moment) (g : Grant) (z : Answer) :
    (read x c s g).bind Report.guarantee = some z ↔
      Admissible x c s ∧ InTerm x c s g ∧ Settled x c z.account ∧
      Explains x c g z.account z := by
  by_cases k : Admissible x c s
  · have h : read x c s g = some (report x c s g) := if_pos ((valid_iff ..).mpr k)
    obtain ⟨_,r,_,_,_,_,a⟩ := (read_iff ..).mp h
    rw [h, Option.some_bind]
    rcases a with ⟨i,w,e,b⟩ | ⟨n,e⟩
    · rw [e, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨k,i,b.1.symm ▸ r,by rw [b.1]; exact b⟩
      rintro ⟨_,_,r',_,sz,why⟩
      have eq : w.account = z.account :=
        b.1.trans (((settled_iff k _).mpr r).symm.trans ((settled_iff k _).mpr r'))
      have amount := b.2.1.trans ((congrArg (min g.bond.cap) (congrArg Row.gap (b.1.symm.trans eq))).trans sz.symm)
      have eff : w.effect = z.effect := by
        rcases b.2.2 with ⟨p,v⟩ | ⟨p,v⟩ <;>
          rcases why with ⟨q,d⟩ | ⟨q,d⟩ <;> first | exact v.trans d.symm | contradiction
      cases w
      cases z
      exact Answer.mk.injEq .. |>.mpr ⟨eq,amount,eff⟩
    simp [e,n]
  simp [read,valid_iff,k]



theorem paid_iff (x : Packet) (c s : Moment) (g : Grant) :
    (read x c s g).bind Report.guarantee =
      some ⟨⟨x.debt.units,0,none⟩,0,.paid⟩ ↔
    Admissible x c s ∧ InTerm x c s g ∧ Full x c := by
  rw [answer_iff]
  simp [Settled, Explains, Full]
  exact fun _ _ a b => Or.inl ⟨a,b.symm⟩



theorem partial_iff (x : Packet) (c s : Moment) (g : Grant)
    (pos : 0 < x.pay.what.units) (short : x.pay.what.units < x.debt.units) :
    let n := x.debt.units - x.pay.what.units
    (read x c s g).bind Report.guarantee =
      some ⟨⟨x.pay.what.units,n,some {x.debt with units := n}⟩,min g.bond.cap n,.inProcess⟩ ↔
    Admissible x c s ∧ InTerm x c s g ∧ Counts x c := by
  dsimp only
  rw [answer_iff]
  simp [Settled, Explains, Full, short, Nat.ne_of_lt short, Nat.ne_of_gt pos,
    Nat.add_sub_of_le (Nat.le_of_lt short)]

theorem lapsed_iff (x : Packet) (c s : Moment) (g : Grant) (t : Moment) :
    (read x c s g).bind Report.lapsedAt = some t ↔
    Admissible x c s ∧ InTerm x c s g ∧ Full x c ∧ posting x = t := by
  by_cases k : Admissible x c s
  · have gate : (arises x c s g && c.through g.bond.closes) = true ↔ InTerm x c s g := by
      rw [Bool.and_eq_true, arises_iff, InTerm]
    rw [read, if_pos ((valid_iff ..).mpr k), Option.some_bind, Report.lapsedAt]
    by_cases i : InTerm x c s g
    · have o := (postedFacts k).2.2
      by_cases f : Full x c
      · have p := (positive_iff k).mpr f.1
        simp only [report, if_pos (gate.mpr i), effect, if_pos ((purpose_iff k i).mpr f)]
        simp [p,k,i,f]
      simp only [report, if_pos (gate.mpr i), effect, if_neg (mt (purpose_iff k i).mp f), o]
      simp [f]
    simp only [report, if_neg (mt gate.mp i)]
    simp [i]
  simp [read, valid_iff, k]

theorem chronology {d : Moment} (h : (read x c s g).bind Report.lapsedAt = some d) :
    x.title.time.earlier x.sheet.opening.when = true ∧
    x.sheet.opening.when.earlier g.bond.opens = true ∧
    g.bond.opens.earlier d = true ∧ d.through c = true ∧
    c.through g.bond.closes = true := by
  obtain ⟨k,⟨⟨i,_,notYet⟩,last⟩,⟨⟨same,seen,free⟩,amount⟩,rfl⟩ := (lapsed_iff ..).mp h
  have after : ¬ (posting x).through g.bond.opens = true := by
    intro a
    exact notYet ⟨⟨same,(posting_iff ..).mp a⟩,amount⟩
  have before : g.bond.opens.earlier (posting x) = true := by
    simp only [Moment.through_iff, Moment.before_iff] at after ⊢
    omega
  exact ⟨k.prior, i.2.2.2.2.2.2.2.1, before, (posting_iff ..).mpr ⟨seen,free⟩,last⟩



theorem comparison (k : Admissible x c s) (i : Issued x c s g) (free : ¬ Held x c) :
    (read x c s g).map Report.account = (Document.read x.sheet c s x.debt g.archive).debtor ∧
    (Document.read x.sheet c s x.debt g.archive).guarantee = none := by
  constructor
  · rw [debtor k]
    change _ = inspect x.sheet c s x.debt
    unfold posted
    split
    · rfl
    next h =>
      have future : ¬ x.pay.time.through c = true :=
        fun t => h ((posting_iff x c).mpr ⟨t,free⟩)
      have empty : visible x.sheet c = [] := by simp [visible,k.one,List.filter,future]
      rw [beforeFirst k.raw.started k.during empty _ k.debt]
      exact beforeFirst (f := {x.sheet with acts := []}) (c := c) (s := s)
        k.raw.started k.during rfl _ k.debt
  cases h : (Document.read x.sheet c s x.debt g.archive).guarantee with
  | none => rfl
  | some z =>
    have past : g.bond.opens.through x.sheet.opening.when = true :=
      ((Document.backed_iff ..).mp h).2.2.2.1.2.2.2.2.2.2.1
    have late := i.2.2.2.2.2.2.2.1
    simp only [Moment.through_iff, Moment.before_iff] at past late
    omega

end Dogma.Windup.Duty.LateBond
