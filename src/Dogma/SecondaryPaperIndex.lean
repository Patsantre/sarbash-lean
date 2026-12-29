import Dogma.SecondaryBatchAnswer
import Dogma.SecondaryBatchDates




set_option autoImplicit false
namespace Dogma.Secondary.Triangle.Batch.PaperIndex
open Means.Instant

abbrev Sheet := Item Offset.Statement
abbrev Stack := List Sheet
def visible (u : Moment) (xs : Stack) := xs.filter (fun e => e.time.through u)
def find (k : Key) : Stack → Option Sheet
  | [] => none
  | y::ys => if y.uid=k then some y else find k ys

theorem equal (k : Key) (xs : Stack) (e : Sheet) (h : Trace.Admissible xs) :
    find k xs=some e ↔ e∈xs ∧ e.uid=k := by
  induction h with
  | nil => simp [find]
  | cons a ys _ sep ih =>
    by_cases p : a.uid=k
    · rw [find,if_pos p,Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨List.mem_cons_self ..,p⟩
      · rintro ⟨m,q⟩
        rcases List.mem_cons.mp m with rfl | u
        · rfl
        · exact ((sep e u).1 (p.trans q.symm)).elim
    · rw [find,if_neg p,ih]
      constructor
      · exact fun h => ⟨List.mem_cons_of_mem _ h.1,h.2⟩
      · rintro ⟨m,q⟩
        rcases List.mem_cons.mp m with rfl | u
        · exact (p q).elim
        · exact ⟨u,q⟩

def original (x : Claim) :=
  x.demand.uid::x.file.history.request.uid::(EventKeys.opt x.file.history.answer ++
    x.file.entries.map Item.uid)

def mount (x : Claim) (u : Moment) (xs : Stack) : Claim :=
  {x with file:={x.file with papers:=fun i => find i (visible u xs)}}

def agrees (x : Claim) (u : Moment) (xs : Stack) (other : List Key) (dates : List Moment) :=
  let ys := visible u xs
  Trace.ordered ys &&
    ys.all (fun e => decide (e.uid∉original x ++ other) &&
      decide (e.time∉priorTimes x ++ dates)) &&
    other.all (fun i => ((x.file.papers i).filter (fun y => y.time.through u))==none) &&
    (oldIds x).all (fun i => (x.file.papers i).filter (fun y => y.time.through u)==find i ys)

def Faithful (x : Claim) (u : Moment) (xs : Stack) (other : List Key) (dates : List Moment) :=
  Trace.Admissible (visible u xs) ∧
  (∀ e∈xs,e.time.through u=true → e.uid∉original x ++ other ∧
    e.time∉priorTimes x ++ dates) ∧
  (∀ i∈other, (x.file.papers i).filter (fun y => y.time.through u)=none) ∧
  ∀ i∈oldIds x,(x.file.papers i).filter (fun y => y.time.through u)=(mount x u xs).file.papers i

theorem complete (x u xs is ts) : agrees x u xs is ts=true ↔ Faithful x u xs is ts := by
  simp [agrees,Faithful,mount,Trace.ordered_iff,List.all_eq_true,and_assoc,visible,List.mem_filter]

theorem indexed {x u xs is ts} (h : Faithful x u xs is ts) (i : Key) (e : Sheet) :
    (mount x u xs).file.papers i=some e ↔ e∈xs ∧ e.time.through u=true ∧ e.uid=i := by
  exact (equal i _ e h.1).trans (by simp [visible,List.mem_filter,and_assoc])

theorem future (u : Moment) (xs : Stack) (e : Sheet) (h : e.time.through u=false) :
    visible u (xs++[e])=visible u xs := by
  induction xs with
  | nil => simp [visible,h]
  | cons a xs ih =>
    change List.filter _ (xs.append [e])=_ at ih
    simp only [visible,List.cons_append,List.filter,ih]

def pay (p : Payment) (u : Moment) (xs : Stack) :=
  {p with x:=mount p.x u xs}

def stableAt (p : Payment) (a : Notice.File) (u : Moment) (xs : Stack)
    (ks : List Key) (ts : List Moment) :=
  agrees p.x u xs (ks ++ newIds p ++ Notice.added (Notice.seen a u))
    (ts ++ (p.actual::p.before).map Item.time ++ Notice.moments (Notice.seen a u))

def review (v : Warning.Horizon) (p : Payment) (a : Notice.File) (d : Lot)
    (s : Answer.Reply) (xs : Stack) :=
  if stableAt p a s.review xs (Answer.events d s) (Answer.times d s) then
    Answer.decideBill v (pay p s.review xs) a d s
  else none

theorem ruling (v p a d s xs f z) : review v p a d s xs=some (f,z) ↔
    let u := s.review
    let h := pay p u xs
    Faithful p.x u xs (Answer.events d s ++ newIds p ++ Notice.added (Notice.seen a u))
      (Answer.times d s ++ (p.actual::p.before).map Item.time ++ Notice.moments (Notice.seen a u)) ∧
    ledger h (Answer.priorPrice h d s)=some f ∧ Answer.Recorded h a d s ∧ s.q.bill.what.amount=f.used ∧
    ∃ e,Opposition.rule v h a f s.q (Answer.earlierRight h d)=some e ∧ z=Answer.resolve h a d s f e := by
  simp only [review,stableAt,←Answer.decision,←complete]
  split <;> simp_all

theorem asOf (v p a d s xs e) (u : (Item.time e).through (Answer.Reply.review s)=false) :
    review v p a d s (xs++[e])=review v p a d s xs := by
  simp only [review,stableAt,agrees,pay,mount,future _ _ e u]

def estimate (i : Plan) (d : Lot) (w : Response) (xs : Stack) :=
  let u := notices i
  if agrees i.x i.t xs (numbers d w ++ i.previous.map Item.uid ++ Notice.added u)
    (appointments d w ++ i.previous.map Item.time ++ Notice.moments u) then
    quote {i with x:=mount i.x i.t xs} d w
  else none

def together (p : Payment) (a : Notice.File) (d : Lot) (w : Response) :=
  let u := Notice.seen a p.cut
  (Notice.Attendance.acts .paid p a).isSome &&
    fresh p.x (p.actual::p.before) u (appointments d w) (numbers d w)

def Together (p : Payment) (a : Notice.File) (d : Lot) (w : Response) :=
  let u := Notice.seen a p.cut
  (∃ b, Notice.Attendance.acts .paid p a=some b) ∧
    Free p.x (p.actual::p.before) u (appointments d w) (numbers d w)

theorem joined (p a d w) : together p a d w=true ↔ Together p a d w := by
  cases k : Notice.Attendance.acts .paid p a <;> simp [together,Together,k,separate]

def verify (p : Payment) (a : Notice.File) (d : Lot) (w : Response) (xs : Stack) :=
  if stableAt p a p.cut xs (numbers d w) (appointments d w) &&
    together (pay p p.cut xs) a d w then
    checkPay (pay p p.cut xs) a d w
  else none

theorem beforehand (i d w xs z) : estimate i d w xs=some z ↔
    let u := notices i
    let j := {i with x:=mount i.x i.t xs}
    Faithful i.x i.t xs (numbers d w ++ i.previous.map Item.uid ++ Notice.added u)
      (appointments d w ++ i.previous.map Item.time ++ Notice.moments u) ∧
    Prepared j d w ∧ stable j.x=true ∧
    ∃ r, Reviewed j.x r ∧ r.booked.principalLeft=j.x.demand.what.amount ∧ z=make j r d := by
  simp only [estimate,←complete]
  split <;> simp_all [priced]

theorem afterwards (p a d w xs z f) : verify p a d w xs=some (z,f) ↔
    let u := p.cut
    let h := pay p u xs
    Faithful p.x u xs (numbers d w ++ newIds p ++ Notice.added (Notice.seen a u))
      (appointments d w ++ (p.actual::p.before).map Item.time ++ Notice.moments (Notice.seen a u)) ∧
    Together h a d w ∧ quote (planAt h a) d w=some z ∧
    h.actual.uid∉numbers d w ++ Notice.added (notices (planAt h a)) ∧ ledger h d.lower=some f := by
  simp only [verify,stableAt,←settled,←complete,←joined]
  split
  · next e => simp [Bool.and_eq_true] at e; simp [e.1,e.2]
  · next e =>
    simp [Bool.and_eq_true] at e
    simp
    intro low full
    rw [e low] at full
    contradiction

theorem allNotices {p a d w xs z f} (q : verify p a d w xs=some (z,f)) :
    let h := pay p p.cut xs
    let u := Notice.seen a p.cut
    Notice.Attributed h.x u ∧ Notice.apart h u=true ∧
    (∃ b, Notice.Attendance.acts .paid h a=some b) ∧
    (∀ i∈numbers d w,i∉Notice.added u) ∧
    (∀ t∈appointments d w,t∉Notice.moments u) := by
  obtain ⟨_,⟨⟨b,r⟩,l,_,j,_⟩,_⟩ := (afterwards ..).mp q
  obtain ⟨_,e,g,_⟩ := (Notice.Attendance.afterPay ..).mp r
  rw [List.append_assoc] at l j
  exact ⟨e,g,⟨b,r⟩,
    fun i m v => Answer.onlyOnce j i m ((Joint.append ..).mpr (.inl v)),
    fun i m v => Answer.onlyOnce l i m ((Joint.append ..).mpr (.inl v))⟩

end Dogma.Secondary.Triangle.Batch.PaperIndex
