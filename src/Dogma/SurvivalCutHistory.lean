import Dogma.SurvivalCut



set_option autoImplicit false
namespace Dogma.Accepted.SurvivalCut
open SurvivingLoss

def Valid (q : Request) (t : Moment) (m : Terms) (es : List Wire) :=
  Frame (q.withRows es).file t ∧ Clean (q.withRows es) m

theorem trim {q t m xs ys e} (h : Valid q t m (xs ++ e :: ys)) : Valid q t m (xs ++ ys) := by
  have sub (as : List Wire) (z : Wire) (hz : z ∈ as ++ ys) : z ∈ as ++ e :: ys := by
    rw [Joint.append] at hz ⊢
    exact hz.imp_right (fun j => List.mem_cons.mpr (.inr j))
  obtain ⟨⟨a,b,c,d,f,g,i,j,k,l,_,r⟩,o,u,v⟩ := h
  have drop (as : List Wire) (ord : Trace.Admissible (as ++ e :: ys)) :
      Trace.Admissible (as ++ ys) := by
    induction as with
    | nil => cases ord with | cons _ _ tail _ => exact tail
    | cons z zs ih =>
      cases ord with
      | cons _ _ tail sep => exact .cons _ _ (ih tail) (fun w hw => sep w (sub zs w hw))
  refine ⟨⟨a,b,c,d,f,g,i,j,k,l,drop xs o,fun z hz => r z (sub xs z hz)⟩,
    drop xs o,fun z hz => u z (sub xs z hz),?_⟩
  intro w hw
  obtain ⟨a,b,c,d,f,g⟩ := v w hw
  exact ⟨a,b,c,d,f,fun z hz => g z (sub xs z hz)⟩



def post (e : Wire) (includeRow stopped : Bool) (b : Bond) (r : Option Position) :=
  if includeRow then
    if e.what.fullAmount == b.units then
      r.map fun p => allocation b.units (e.what.paid + (p.cash.credited + p.cash.extra)) stopped
    else none
  else r

def update (e : Wire) (includeRow stopped : Bool) (a : Answer) : Answer :=
  (a.1,a.2.1,a.2.2.map fun z => (z.1,post e includeRow stopped z.1 z.2))

theorem increase (q t m xs ys e) :
    total (receipts (q.withRows (xs ++ e :: ys)) t m) =
      (if pays q t m e then e.what.paid else 0) +
        total (receipts (q.withRows (xs ++ ys)) t m) := by
  change total ((xs ++ e :: ys).filter (pays q t m)) = _ + total ((xs ++ ys).filter (pays q t m))
  induction xs with
  | nil => simp only [List.nil_append,List.filter_cons]; split <;> simp [total]
  | cons w xs ih =>
    simp only [List.cons_append,List.filter_cons]
    split <;> simp only [total,ih] <;> omega

private theorem nominal (q t m xs ys e) (b : Bond) :
    ((receipts (q.withRows (xs ++ e :: ys)) t m).all (fun w => w.what.fullAmount == b.units) = true) ↔
      (receipts (q.withRows (xs ++ ys)) t m).all (fun w => w.what.fullAmount == b.units) = true ∧
      (pays q t m e = true → e.what.fullAmount = b.units) := by
  let ok := fun w : Wire => w.what.fullAmount == b.units
  change ((xs ++ e :: ys).filter (pays q t m)).all ok = true ↔
    ((xs ++ ys).filter (pays q t m)).all ok = true ∧ _
  induction xs with
  | nil =>
    simp only [List.nil_append,List.filter_cons]
    split <;> rename_i h <;> simp [h,ok,and_comm]
  | cons w xs ih =>
    simp only [List.cons_append,List.filter_cons]
    split <;> simp only [List.all_cons,Bool.and_eq_true,ih,and_assoc]

theorem ledgerInsert {q t m xs ys e} (h : Valid q t m (xs ++ e :: ys)) (b : Bond) :
    ledger (q.withRows (xs ++ e :: ys)) t m b =
      post e (pays q t m e) (cutoff q t m).isSome b (ledger (q.withRows (xs ++ ys)) t m b) := by
  have full (face n : Nat) (s : Bool) :
      (allocation face n s).cash.credited + (allocation face n s).cash.extra = n := by
    cases s <;> simp [allocation,settle] <;> omega
  have stop (es) : cutoff (q.withRows es) t m = cutoff q t m := rfl
  simp only [ledger,post,(clean_iff ..).mpr h.2,(clean_iff ..).mpr (trim h).2,
    Bool.true_and,nominal q t m xs ys e b,stop,increase q t m xs ys e]
  by_cases ok : pays q t m e = true
  · by_cases face : e.what.fullAmount = b.units
    · simp only [ok,face,beq_self_eq_true,if_true,imp_self,true_implies,and_true]
      split <;> simp [full]
    · simp [ok,face]
  · simp [ok]



theorem insertOne {q t m xs ys e} (h : Valid q t m (xs ++ e :: ys)) :
    review (q.withRows (xs ++ e :: ys)) t m =
      (review (q.withRows (xs ++ ys)) t m).map (update e (pays q t m e) (cutoff q t m).isSome) := by
  have a : assess (q.withRows (xs ++ e :: ys)) t = assess (q.withRows (xs ++ ys)) t := by
    rw [assess,assess,if_pos ((entered_iff ..).mpr h.1),
      if_pos ((entered_iff ..).mpr (trim h).1)]
    rfl
  rw [review,review,a]
  cases assess (q.withRows (xs ++ ys)) t with
  | none => rfl
  | some z =>
    obtain ⟨s,v,_|b⟩ := z
    · rfl
    · simp only [Option.map,update,ledgerInsert h]

theorem unchanged {q t m xs ys e} (h : Valid q t m (xs ++ e :: ys)) (skip : ¬ Payment q t m e) :
    review (q.withRows (xs ++ e :: ys)) t m = review (q.withRows (xs ++ ys)) t m := by
  rw [insertOne h]
  have no := Bool.eq_false_iff.mpr (mt (pays_iff ..).mp skip)
  rw [no]
  cases review (q.withRows (xs ++ ys)) t m with
  | none => rfl
  | some z => obtain ⟨s,v,_|⟨b,u⟩⟩ := z <;> rfl



theorem reduced {q t m xs ys e s v b p} (h : Valid q t m (xs ++ e :: ys))
    (ok : Payment q t m e) (face : e.what.fullAmount = b.units)
    (live : ¬∃ c, Effective q t m c)
    (before : review (q.withRows (xs ++ ys)) t m = some (s,v,some (b,some p))) :
    ∃ r, review (q.withRows (xs ++ e :: ys)) t m = some (s,v,some (b,some r)) ∧
      r.outstanding = p.outstanding - e.what.paid ∧
      r.cash.credited = p.cash.credited + min p.outstanding e.what.paid ∧
      r.cash.extra = p.cash.extra + (e.what.paid - p.outstanding) ∧
      (current b r = none ↔ p.outstanding ≤ e.what.paid) := by
  have stop : cutoff q t m = none := by
    cases j : cutoff q t m with
    | none => rfl
    | some a => exact (live ⟨a,(cutoff_iff ..).mp j⟩).elim
  have nodeal : cutoff (q.withRows (xs ++ ys)) t m = none := stop
  rw [insertOne h,before,(pays_iff ..).mpr ok,stop]
  refine ⟨allocation b.units (e.what.paid + (p.cash.credited + p.cash.extra)) false,?_,?_⟩
  · simp [update,post,face]
  · rw [(cash before).1,nodeal]
    simp [allocation,settle,current]
    omega



theorem relocate {q t m xs ys us vs e} {u : Moment}
    (same : xs ++ ys = us ++ vs)
    (left : Valid q t m (xs ++ e :: ys))
    (right : Valid q t m (us ++ {e with time := u} :: vs))
    (equiv : Payment q t m e ↔ Payment q t m {e with time := u}) :
    review (q.withRows (xs ++ e :: ys)) t m =
      review (q.withRows (us ++ {e with time := u} :: vs)) t m := by
  have eq : pays q t m e = pays q t m {e with time := u} := by
    apply Bool.eq_iff_iff.mpr
    rwa [pays_iff,pays_iff]
  rw [insertOne left,insertOne right,same,eq]
  rfl



theorem across {q t m xs ys us vs e} {u : Moment}
    (same : xs ++ ys = us ++ vs)
    (left : Valid q t m (xs ++ e :: ys))
    (right : Valid q t m (us ++ {e with time := u} :: vs))
    (loss : q.record.damage.atTime.earlier e.time = true)
    (prior : e.time.earlier q.file.goods.act.time = true)
    (later : q.file.goods.act.time.earlier u = true) (seen : u.through t = true)
    (openUntil : ∀ c, Effective q t m c → u.earlier c.time = true) :
    review (q.withRows (xs ++ e :: ys)) t m =
      review (q.withRows (us ++ {e with time := u} :: vs)) t m := by
  have before := Moment.trans prior later
  have early : e.time.through t = true := by
    rw [Moment.before_iff] at before
    rw [Moment.through_iff] at seen ⊢
    omega
  have openAt : ∀ c, Effective q t m c → e.time.earlier c.time = true :=
    fun c j => Moment.trans before (openUntil c j)
  apply relocate same left right
  simp only [Payment,destination,loss,Moment.trans loss before,early,seen]
  repeat' apply and_congr_right <;> intro
  exact iff_of_true openAt openUntil



theorem sameFinding {q t m xs ys e} (h : Valid q t m (xs ++ e :: ys)) :
    (review (q.withRows (xs ++ e :: ys)) t m).map forget =
      (evaluate (q.withRows (xs ++ ys)) t m).map forget := by
  rw [projection,projected,assess,assess,if_pos ((entered_iff ..).mpr h.1),
    if_pos ((entered_iff ..).mpr (trim h).1)]
  rfl

theorem collision (q : Request) (t m) (xs ys : List Wire) (e w : Wire)
    (hw : w ∈ ys) (dup : e.uid = w.uid) :
    review (q.withRows (xs ++ e :: ys)) t m = none :=
  (outside ..).mpr ((rejected_iff ..).mp (duplicate q t m xs ys e w hw dup))



theorem noDouble {q r t u m s v b p s' v' b' p'}
    (same : q.file.awards = r.file.awards) (distinct : address q ≠ address r)
    (h : review q t m = some (s,v,some (b,some p)))
    (j : review r u m = some (s',v',some (b',some p'))) :
    p.cash.credited + p.cash.extra + (p'.cash.credited + p'.cash.extra) ≤ total q.file.awards ∧
    p.cash.credited + p'.cash.credited ≤ total q.file.awards ∧
    ∀ e ∈ receipts q t m, ∀ w ∈ receipts r u m, e.uid ≠ w.uid := by
  have only (e : Wire) (a : pays q t m e = true) (c : pays r u m e = true) : False :=
    distinct (((pays_iff ..).mp a).1.symm.trans ((pays_iff ..).mp c).1)
  have bound (es : List Wire) :
      total (es.filter (pays q t m)) + total (es.filter (pays r u m)) ≤ total es := by
    induction es with
    | nil => exact Nat.le_refl _
    | cons e es ih =>
      simp only [List.filter_cons]
      split <;> split <;> simp only [total] <;>
        first | omega | exact (only e (by assumption) (by assumption)).elim
  have lim := bound q.file.awards
  have a := (cash h).2.1
  have c := (cash j).2.1
  unfold receipts at a c
  rw [← same] at c
  refine ⟨by omega,by omega,?_⟩
  intro e he w hw eq
  obtain ⟨mem,yes⟩ := List.mem_filter.mp he
  obtain ⟨other,yes'⟩ := List.mem_filter.mp hw
  rw [← same] at other
  have ord := ((review_iff ..).mp h).2.2.2.1.1.1
  have ident := Trace.unique_id ord mem other eq
  subst w
  exact only e yes yes'

end Dogma.Accepted.SurvivalCut
