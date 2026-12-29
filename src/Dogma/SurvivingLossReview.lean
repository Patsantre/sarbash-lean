import Dogma.SurvivingLossMoney

set_option autoImplicit false
namespace Dogma.Accepted.SurvivingLoss
open Redress



abbrev Answer := State × Fault.Result × Option (Bond × Option Position)

def evaluate (q : Request) (t : Moment) (m : Terms) : Option Answer :=
  (assess q t).map fun (s,v,o) => (s,v,o.map fun b => (b,account q t m b))

def forget (z : Answer) : Finding := (z.1,z.2.1,z.2.2.map Prod.fst)

theorem projected (q t m) : (evaluate q t m).map forget = assess q t := by
  unfold evaluate
  cases assess q t with
  | none => rfl
  | some z => obtain ⟨s,v,_|b⟩ := z <;> rfl

theorem preserves (q : Request) (t : Moment) (m : Terms) (h : q.file.awards = []) :
    (evaluate q t m).map forget = After.review q.file t q.fault q.record := by
  rw [projected,emptyProjection _ _ h]

theorem rejected_iff (q t m) : evaluate q t m = none ↔ ¬ Scope q t := by
  rw [←outside_iff,evaluate]
  cases assess q t <;> simp

theorem unproved_iff (q t m s v) :
    evaluate q t m = some (s,v,none) ↔
      s = .ended ∧ Scope q t ∧ Verdict q t v ∧ ¬∃ b, Title q t v b := by
  rw [←noAward_iff,evaluate]
  cases assess q t with
  | none => simp
  | some z => obtain ⟨u,w,_|b⟩ := z <;> simp

theorem issued_iff (q t m s v b r) :
    evaluate q t m = some (s,v,some (b,r)) ↔
      assess q t = some (s,v,some b) ∧ account q t m b = r := by
  constructor
  · intro h
    have k := projected q t m
    rw [h] at k
    have g : assess q t = some (s,v,some b) := k.symm
    rw [evaluate,g] at h
    exact ⟨g,by simpa using h⟩
  · rintro ⟨h,rfl⟩
    rw [evaluate,h]
    rfl

theorem disputed_iff (q t m s v b) :
    evaluate q t m = some (s,v,some (b,none)) ↔
      s = .ended ∧ Scope q t ∧ Title q t v b ∧ ¬Certified q t m b := by
  rw [issued_iff,award_iff]
  simp [account,certified_iff,and_assoc]

theorem evaluate_iff (q t m s v b p) :
    evaluate q t m = some (s,v,some (b,some p)) ↔
      s = .ended ∧ Scope q t ∧ Title q t v b ∧ Certified q t m b ∧ Stated q t m b p := by
  rw [issued_iff,award_iff,account_iff,and_assoc,and_assoc]

theorem noRevival {q t m s v r} (h : evaluate q t m = some (s,v,r)) :
    s = .ended ∧ classify .acceptance q.file true = .ended ∧
    Completion.read .delivery q.file t = [.noConclusion] := by
  have a := projected q t m
  rw [h] at a
  have w : assess q t = some (s,v,r.map Prod.fst) := a.symm
  exact ⟨(original w).1,(original w).2.1,(original w).2.2.1⟩



theorem acceptedHistory {q t m s v r} (h : evaluate q t m = some (s,v,r)) :
    (⟨s,true,false,bothBefore q.file,true⟩ : Accepted.Result) ∈ answers .acceptance q.file t := by
  have a := projected q t m
  rw [h] at a
  have w : assess q t = some (s,v,r.map Prod.fst) := a.symm
  obtain ⟨e,k,_⟩ := (finding_iff ..).mp ⟨_,w⟩
  have enteredNow := (entered_iff ..).mpr k.1
  have bad : q.file.faulty = false := k.2.1.2.2.2.2.2.1
  obtain ⟨_,gone,_,miss,yes⟩ := original w
  rw [answers,if_pos enteredNow,yes,e]
  change _ ∈ [Accepted.consequence .acceptance q.file true]
  simp [Accepted.consequence,late,miss,bad,gone]



theorem conserved {q t m s v b p} (h : evaluate q t m = some (s,v,some (b,some p))) :
    p.cash.credited + p.released + p.outstanding = b.units ∧
    p.cash.credited + p.cash.extra = total (rows q t m) ∧
    p.cash.credited = min b.units (total (rows q t m)) ∧
    (p.cash.credited = b.units ↔ b.units ≤ total (rows q t m)) ∧
    (p.outstanding = 0 ↔ b.units ≤ total (rows q t m) ∨ ∃ c, Effective q t m c) ∧
    (0 < p.outstanding ↔ total (rows q t m) < b.units ∧ ¬∃ c, Effective q t m c) := by
  have w := (evaluate_iff ..).mp h
  have k := (position_iff ..).mpr w.2.2.2.2
  rw [← k]
  simp only [position,← cutoff_iff]
  cases cutoff q t m <;> simp [settle] <;> omega



theorem openAmount {q t m s v b p} (h : evaluate q t m = some (s,v,some (b,some p)))
    (live : ¬∃ c, Effective q t m c) :
    p.released = 0 ∧ p.outstanding = b.units - total (rows q t m) := by
  have a := ((evaluate_iff ..).mp h).2.2.2.2.2.2.2 live
  obtain ⟨g,_,k,_⟩ := conserved h
  exact ⟨a,by omega⟩



def current (b : Bond) (p : Position) : Option Bond :=
  if 0 < p.outstanding then some {b with units := p.outstanding} else none

theorem current_iff {q t m s v b p} (h : evaluate q t m = some (s,v,some (b,some p))) (c) :
    current b p = some c ↔ total (rows q t m) < b.units ∧
      (¬∃ a, Effective q t m a) ∧ {b with units := b.units - total (rows q t m)} = c := by
  have live := (conserved h).2.2.2.2.2
  constructor
  · intro w
    unfold current at w
    split at w
    · next pos =>
      obtain ⟨a,d⟩ := live.mp pos
      rw [(openAmount h d).2] at w
      exact ⟨a,d,Option.some.inj w⟩
    · cases w
  · rintro ⟨a,d,rfl⟩
    rw [current,if_pos (live.mpr ⟨a,d⟩),(openAmount h d).2]

theorem extinguished_iff {q t m s v b p} (h : evaluate q t m = some (s,v,some (b,some p))) :
    current b p = none ↔ b.units ≤ total (rows q t m) ∨ ∃ a, Effective q t m a := by
  rw [← (conserved h).2.2.2.2.1]
  simp [current]



def transfer (m : Terms) (e : Wire) : Item Delivery :=
  ⟨e.uid,e.deal,e.time,⟨(m.mark e.uid).claim,e.what.payer,e.what.recipient,
    .money (m.mark e.uid).currency,e.what.paid⟩⟩

theorem onlyDerivative {q t m s v b r} (h : evaluate q t m = some (s,v,some (b,r)))
    {e} (w : e ∈ rows q t m) :
    b.direct (transfer m e) = true ∧ q.file.order.claim.direct (transfer m e) = false ∧
    q.record.damage.atTime.through e.time = true ∧ e.time.through t = true := by
  have a := ((issued_iff ..).mp h).1
  obtain ⟨k,_,d,c,obj,_,_,deal,_,id⟩ := distinctRight a
  have mode : b.conduct = .doAct := by
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ((award_iff ..).mp a).2.2
    rfl
  obtain ⟨dst,payee,recp,_,cur,_,u,j,pos,_⟩ := ((row_iff ..).mp w).2
  simp only [destination,address,Prod.mk.injEq] at dst
  have addr := dst.2.2.trans id.symm
  have miss : (m.mark e.uid).claim ≠ q.file.order.claim.key := addr.symm ▸ k
  exact ⟨by simp [transfer,Bond.direct,mode,d,c,obj,deal,dst.1,addr,payee,recp,cur,pos],
    by simp [transfer,Bond.direct,miss],by simp [Moment.through,u],j⟩

private theorem mapped (m : Terms) {xs : List Wire} (h : Trace.Admissible xs) :
    Trace.Admissible (xs.map (transfer m)) := by
  induction h with
  | nil => exact .nil
  | cons e es _ sep ih =>
    refine .cons _ _ ih ?_
    intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact sep w hw



theorem demandBridge {q t m s v b p} (h : evaluate q t m = some (s,v,some (b,some p))) :
    let xs := (rows q t m).map (transfer m)
    Redress.demand q.fault.breach t q.record.damage true xs =
      some (p.released + p.outstanding) ∧ volume q.file.order.claim t xs = 0 := by
  obtain ⟨_,scope,title,cert,_⟩ := (evaluate_iff ..).mp h
  obtain ⟨_,_,_,_,i,k,eq⟩ := title
  have fresh : q.record.damage.id ≠ q.fault.breach.debt.key := by rw [scope.2.2.1]; exact k
  have g := (Redress.cause _ _ _ true b).mpr ⟨i,rfl,fresh,eq⟩
  have tr : Trace.Admissible (rows q t m) := Trace.ordered_subset cert.1.1 _
  have vols (es : List Wire) (sub : ∀ e ∈ es, e ∈ rows q t m) :
      volume b t ((es.map (transfer m)).filter fun e => q.record.damage.atTime.through e.time)
        = total es ∧ volume q.file.order.claim t (es.map (transfer m)) = 0 := by
    induction es with
    | nil => exact ⟨rfl,rfl⟩
    | cons e es ih =>
      obtain ⟨x,y,u,j⟩ := onlyDerivative h (sub e (by simp))
      obtain ⟨l,n⟩ := ih (fun w hw => sub w (by simp [hw]))
      have u' : q.record.damage.atTime.through (transfer m e).time = true := u
      have j' : (transfer m e).time.through t = true := j
      simp only [List.map_cons,List.filter_cons,u',if_true,volume,total,x,y,j',l,n]
      simp [transfer]
  obtain ⟨l,n⟩ := vols (rows q t m) (fun _ w => w)
  obtain ⟨a,_,d,_⟩ := conserved h
  have diff : b.units - total (rows q t m) = p.released + p.outstanding := by omega
  refine ⟨(Redress.demand_iff ..).mpr ⟨b,g,mapped m tr,_,(received_iff ..).mp l,diff⟩,n⟩

private theorem subset_insert (xs ys : List Wire) (e w : Wire) (h : w ∈ xs ++ ys) :
    w ∈ xs ++ e::ys := by
  rcases Joint.append.mp h with a|a
  · exact Joint.append.mpr (.inl a)
  · exact Joint.append.mpr (.inr (List.mem_cons.mpr (.inr a)))

private theorem ordered_drop (xs ys : List Wire) (e : Wire)
    (h : Trace.Admissible (xs ++ e::ys)) : Trace.Admissible (xs ++ ys) := by
  induction xs with
  | nil => cases h with | cons _ _ k _ => exact k
  | cons w xs ih =>
    cases h with
    | cons _ _ k j => exact .cons _ _ (ih k) (fun u hu => j u (subset_insert xs ys e u hu))

private theorem frame_drop (q : Request) (t xs ys e)
    (h : Frame (q.withRows (xs ++ e::ys)).file t) :
    Frame (q.withRows (xs ++ ys)).file t := by
  obtain ⟨a,b,c,d,f,g,i,j,k,l,o,r⟩ := h
  exact ⟨a,b,c,d,f,g,i,j,k,l,ordered_drop xs ys e o,
    fun u hu => r u (subset_insert xs ys e u hu)⟩

private theorem clean_drop (q : Request) (m xs ys e)
    (h : Clean (q.withRows (xs ++ e::ys)) m) : Clean (q.withRows (xs ++ ys)) m := by
  obtain ⟨o,k,g⟩ := h
  refine ⟨ordered_drop xs ys e o,fun u hu => k u (subset_insert xs ys e u hu),?_⟩
  intro c hc
  obtain ⟨a,b,d,f,j,r⟩ := g c hc
  exact ⟨a,b,d,f,j,fun u hu => r u (subset_insert xs ys e u hu)⟩

private theorem rows_drop (q t m xs ys e) (h : ¬ Counts q t m e) :
    rows (q.withRows (xs ++ e::ys)) t m = rows (q.withRows (xs ++ ys)) t m := by
  change (xs ++ e::ys).filter (counts q t m) = (xs ++ ys).filter (counts q t m)
  induction xs with
  | nil => simp only [List.nil_append,List.filter_cons,if_neg (mt (counts_iff ..).mp h)]
  | cons w xs ih => simp only [List.cons_append,List.filter_cons,ih]



theorem irrelevant (q t m xs ys e) (skip : ¬ Counts q t m e)
    (f : Frame (q.withRows (xs ++ e::ys)).file t)
    (k : Clean (q.withRows (xs ++ e::ys)) m) :
    evaluate (q.withRows (xs ++ e::ys)) t m = evaluate (q.withRows (xs ++ ys)) t m := by
  have base : assess (q.withRows (xs ++ e::ys)) t = assess (q.withRows (xs ++ ys)) t := by
    rw [assess,assess,if_pos ((entered_iff ..).mpr f),
      if_pos ((entered_iff ..).mpr (frame_drop q t xs ys e f))]
    rfl
  have money (b) : account (q.withRows (xs ++ e::ys)) t m b =
      account (q.withRows (xs ++ ys)) t m b := by
    simp only [account,certified,position,(clean_iff ..).mpr k,
      (clean_iff ..).mpr (clean_drop q m xs ys e k),rows_drop q t m xs ys e skip]
    rfl
  simp only [evaluate,base,money]

theorem foreign (q t m xs ys e) (diff : destination m e ≠ address q)
    (f : Frame (q.withRows (xs ++ e::ys)).file t)
    (k : Clean (q.withRows (xs ++ e::ys)) m) :
    evaluate (q.withRows (xs ++ e::ys)) t m = evaluate (q.withRows (xs ++ ys)) t m :=
  irrelevant q t m xs ys e (fun h => diff h.1) f k


theorem duplicate (q : Request) (t m) (xs ys : List Wire) (e w : Wire)
    (hw : w ∈ ys) (dup : e.uid = w.uid) :
    evaluate (q.withRows (xs ++ e::ys)) t m = none := by
  have bad : ¬ Trace.Admissible (xs ++ e::ys) := by
    intro h
    induction xs with
    | nil => cases h with | cons _ _ _ j => exact (j w hw).1 dup
    | cons _ xs ih => cases h with | cons _ _ u _ => exact ih u
  rw [rejected_iff]
  rintro ⟨⟨_,_,_,_,_,_,_,_,_,_,o,_⟩,_⟩
  exact bad o

private theorem amount_insert (q t m xs ys e) (ok : Counts q t m e) :
    total (rows (q.withRows (xs ++ e::ys)) t m) =
      e.what.paid + total (rows (q.withRows (xs ++ ys)) t m) := by
  change total ((xs ++ e::ys).filter (counts q t m)) =
    e.what.paid + total ((xs ++ ys).filter (counts q t m))
  induction xs with
  | nil => simp only [List.nil_append,List.filter_cons,if_pos ((counts_iff ..).mpr ok),total]
  | cons w xs ih =>
    simp only [List.cons_append,List.filter_cons]
    split <;> simp only [total,ih] <;> omega



theorem changedID {q t m xs ys e id s v b p p'}
    (ok : Counts q t m e) (miss : destination m {e with uid := id} ≠ address q)
    (a : evaluate (q.withRows (xs ++ e::ys)) t m = some (s,v,some (b,some p)))
    (c : evaluate (q.withRows (xs ++ {e with uid := id}::ys)) t m =
      some (s,v,some (b,some p'))) :
    p.cash.credited + p.cash.extra = e.what.paid + (p'.cash.credited + p'.cash.extra) ∧
    p ≠ p' := by
  have x := (conserved a).2.1
  have y := (conserved c).2.1
  rw [amount_insert q t m xs ys e ok] at x
  rw [rows_drop q t m xs ys _ (fun w => miss w.1)] at y
  have pos := ok.2.2.2.2.2.2.2.2.1
  refine ⟨by omega,?_⟩
  intro h
  subst p'
  omega


theorem onePayment {q r : Request} {t u m e w}
    (ok : Trace.Admissible q.file.awards) (shared : q.file.awards = r.file.awards)
    (a : e ∈ rows q t m) (b : w ∈ rows r u m) (same : e.uid = w.uid) :
    e = w ∧ address q = address r := by
  obtain ⟨i,j⟩ := (row_iff ..).mp a
  obtain ⟨k,l⟩ := (row_iff ..).mp b
  rw [← shared] at k
  have eq := Trace.unique_id ok i k same
  subst w
  exact ⟨rfl,j.1.symm.trans l.1⟩

theorem cashBound (q r t u m) (xs : List Wire) (different : address q ≠ address r) :
    total (xs.filter (counts q t m)) + total (xs.filter (counts r u m)) ≤ total xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have exclusive : counts q t m e = true → counts r u m e = true → False := by
      intro a b
      exact different (((counts_iff ..).mp a).1.symm.trans ((counts_iff ..).mp b).1)
    simp only [List.filter_cons]
    split <;> split <;> simp only [total] <;> first | omega | exact False.elim (exclusive (by assumption) (by assumption))



def joint (q r : Request) (t : Moment) (m : Terms) : Option (Answer × Answer) := do
  if q.file.awards != r.file.awards || address q == address r then none
  else
    let a ← evaluate q t m
    let b ← evaluate r t m
    return (a,b)

theorem joint_iff (q r t m a b) : joint q r t m = some (a,b) ↔
    q.file.awards = r.file.awards ∧ address q ≠ address r ∧
    evaluate q t m = some a ∧ evaluate r t m = some b := by
  by_cases h : q.file.awards = r.file.awards <;> by_cases j : address q = address r <;>
    simp [joint,h,j,bind,Option.bind_eq_some,and_assoc]

theorem noDouble {q r t m s v b p s' v' b' p'}
    (h : joint q r t m = some ((s,v,some (b,some p)),(s',v',some (b',some p')))) :
    p.cash.credited + p.cash.extra + (p'.cash.credited + p'.cash.extra) ≤ total q.file.awards ∧
    p.cash.credited + p'.cash.credited ≤ total q.file.awards ∧
    (∀ e ∈ rows q t m, ∀ w ∈ rows r t m, e.uid ≠ w.uid) := by
  obtain ⟨g,d,a,c⟩ := (joint_iff ..).mp h
  have k := cashBound q r t t m q.file.awards d
  have j := (conserved a).2.1
  have l := (conserved c).2.1
  unfold rows at j l
  rw [← g] at l
  have tr := ((evaluate_iff ..).mp a).2.2.2.1.1.1
  exact ⟨by omega,by omega,fun _ i _ w eq => d (onePayment tr g i w eq).2⟩

end Dogma.Accepted.SurvivingLoss
