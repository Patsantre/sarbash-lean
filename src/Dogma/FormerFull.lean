import Dogma.OpenLetterProof
import Dogma.KnownLetter
import Dogma.CessionOutcomeLaw




set_option autoImplicit false

namespace Dogma.Cession.Mail.WithoutLetter.Common.FormerFull
open Outcomes Bank.Remainder Original
open NoticeRisk (Post)
open NoticeRisk.Subject (Passing)

def row (y : Item Delivery) : Item Action := ⟨y.uid,y.deal,y.time,.pay y.what⟩
def start (r : Right) (m : Move) (c : Basis) (a : Bool) : Item Action :=
  ⟨m.id,r.b.deal,m.date,.pass m c a⟩

def file (x : Passing) (f : Post) (t : Moment) (ys : List (Item Delivery)) : Case :=
  ⟨x.r,f.box,t,start x.r x.m x.cause x.permission :: ys.map row,f.inventory⟩

def Full (r : Right) (m : Move) (c : Basis) (a : Bool) :=
  ∃ s, Change r ⟨m,c,some m.date⟩ m.date a s ∧ s.prior.b.units = 0

theorem full_iff (r m c a) :
    (transfer (beginAt r) m c a).isSome = true ↔ Full r m c a := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨z,h,g,_⟩ := (step_iff ..).mp h
    exact ⟨z,h,g⟩
  · rintro ⟨z,h,g⟩
    exact ⟨_,(step_iff ..).mpr ⟨z,h,g,rfl⟩⟩

theorem opened {r m c a} (h : Full r m c a) :
    transfer (beginAt r) m c a = some (Fiction.opened r m) := by
  obtain ⟨s,w⟩ := Option.isSome_iff_exists.mp ((full_iff ..).mpr h)
  exact w.trans (congrArg some (Fiction.original w).1)

def Payments (k : Deal) (t : Moment) (xs : Series) :=
  ∀ x ∈ xs, x.deal = k ∧ x.time.through t = true ∧ ∃ d, x.what = .pay d

def payments (k : Deal) (t : Moment) (xs : Series) :=
  xs.all fun x => x.deal == k && x.time.through t &&
    match x.what with | .pay _ => true | _ => false

theorem payments_iff (k t xs) : payments k t xs = true ↔ Payments k t xs := by
  rw [payments,List.all_eq_true,Payments]
  apply forall_congr'
  intro x
  cases x.what <;> simp [and_assoc]

def Facts (q : Case) (m : Move) :=
  Trace.Admissible (atDate q.date q.moves) ∧ q.inventory ≠ .conflict ∧
  ConsistentDates q.mail m q.date ∧
  ∃ c a xs, atDate q.date q.moves = start q.right m c a :: xs ∧
    Full q.right m c a ∧ Payments q.right.b.deal q.date xs

def checkRows (q : Case) (xs : Series) : Option Move :=
  match xs with
  | ⟨i,j,z,.pass m c a⟩ :: ys =>
    if Trace.ordered xs && i == m.id && j == q.right.b.deal && z == m.date &&
       q.inventory != .conflict && sequenceOK q.mail m q.date &&
       (transfer (beginAt q.right) m c a).isSome && payments q.right.b.deal q.date ys
    then some m else none
  | _ => none

def check (q : Case) := checkRows q (atDate q.date q.moves)

theorem check_iff (q m) : check q = some m ↔ Facts q m := by
  unfold check Facts
  generalize atDate q.date q.moves = xs
  cases xs with
  | nil => simp [checkRows]
  | cons x ys =>
    obtain ⟨i,j,z,w⟩ := x
    cases w with
    | pay => simp [checkRows,start]
    | pass n c a =>
      simp only [checkRows]
      constructor
      · intro h
        split at h <;> try contradiction
        rename_i good
        simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Trace.ordered_iff,
          sequence_iff,full_iff,payments_iff] at good
        obtain ⟨⟨⟨⟨⟨⟨⟨tr,rfl⟩,rfl⟩,rfl⟩,inv⟩,dates⟩,ok⟩,ps⟩ := good
        cases h
        exact ⟨tr,inv,dates,c,a,ys,rfl,ok,ps⟩
      · rintro ⟨tr,inv,dates,d,g,xs,form,ok,ps⟩
        cases form
        apply if_pos
        simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Trace.ordered_iff,
          sequence_iff,full_iff,payments_iff]
        exact ⟨⟨⟨⟨⟨⟨⟨tr,trivial⟩,trivial⟩,trivial⟩,inv⟩,dates⟩,ok⟩,ps⟩

theorem active {q m} (h : Facts q m) :
    m.date.through q.date = true ∧ Matches q.right m ∧ 0 < q.right.b.units := by
  obtain ⟨_,_,_,c,a,xs,e,⟨s,g,_⟩,_⟩ := h
  have i : start q.right m c a ∈ atDate q.date q.moves := e.symm ▸ List.Mem.head _
  exact ⟨(List.mem_filter.mp i).2,g.2.2.1,g.2.2.2.1⟩

theorem previous {q o} (h : Valid q o) : Facts q o.move := by
  obtain ⟨⟨tr,c,a,xs,e,g,k⟩,inv,d⟩ := h
  have j := (Fiction.original g).1
  have id : o.state.current.b.deal = q.right.b.deal := by rw [j]; rfl
  rw [id] at k
  refine ⟨tr,inv,d,c,a,xs,e,(full_iff ..).mp (by rw [g]; rfl),?_⟩
  clear e g j id tr
  generalize o.state.current.b.units = n at k
  induction k with
  | nil => simp [Payments]
  | cons l _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl|u
    · exact ⟨rfl,l,_,rfl⟩
    · exact ih x u

def points (q : Case) := q.date :: (atDate q.date q.moves).map Item.time

theorem through {q : Case} {t} (h : t ∈ points q) : t.through q.date = true := by
  rcases List.mem_cons.mp h with rfl|k
  · simp [Moment.through]
  obtain ⟨x,w,rfl⟩ := List.mem_map.mp k
  exact (List.mem_filter.mp w).2


structure Same (q : Case) (m : Move) (b c : Box) : Prop where
  got : ∀ t ∈ points q, seen b t m = seen c t m
  prior : ∀ t ∈ points q, priorDelivery b t m = priorDelivery c t m
  old : Demand.old b q.date m = Demand.old c q.date m
  shown : b.evidence.any (adequate m q.date) = c.evidence.any (adequate m q.date)

def align (c : Box) (m : Move) (p : Schedule) : Schedule :=
  fun t => sample c t (if seen (p t) t m then some m else none)

theorem aligned {q m b c p} (e : Same q m b c) (k : Consistent b p) :
    Consistent c (align c m p) ∧
    ∀ t ∈ points q, seen (p t) t m = seen (align c m p t) t m := by
  refine ⟨fun _ => trialAllowed _ _ _,?_⟩
  intro t i
  rw [Bool.eq_iff_iff,align,inSample,← e.got t i,← e.prior t i]
  constructor
  · exact fun a => .inr ⟨if_pos a,(k t m).2 a⟩
  · rintro (a|⟨h,_⟩)
    · exact (k t m).1 a
    split at h
    · assumption
    contradiction

def Preserved (r : Right) (m : Move) (v : Book) :=
  v.state.history = [m] ∧ v.state.first = r.b.creditor ∧
    v.state.current = {r with b:={r.b with creditor:=m.next,units:=v.state.current.b.units}}

private theorem tailRun {r m t b c p s xs} (ys : Payments r.b.deal t xs)
    (db : ConsistentDates b m t) (dc : ConsistentDates c m t)
    (eq : ∀ x ∈ xs, seen (p x.time) x.time m = seen (s x.time) x.time m)
    (u : Book) (init : Preserved r m u) :
    ∃ v, play b p (some u) xs = some v ∧ play c s (some u) xs = some v ∧ Preserved r m v := by
  induction xs generalizing u with
  | nil => exact ⟨u,rfl,rfl,init⟩
  | cons x xs ih =>
    obtain ⟨i,j,z,w⟩ := x
    obtain ⟨rfl,tm,d,rfl⟩ := ys _ (.head _)
    have atPay (f : Box) (a : ConsistentDates f m t) :
        datesIn f z u.state.history = true := by
      rw [init.1,chainDates]
      simpa using Original.before a tm
    let y := Item.mk i r.b.deal z d
    let v := Outcomes.append u y (consume (p z) u.state y)
    have deal : u.state.current.b.deal = r.b.deal := by rw [init.2.2]
    have step (f k : Box) (a : ConsistentDates f m t) (e : seen k z m = seen (p z) z m) :
        stage f k u ⟨i,r.b.deal,z,.pay d⟩ = some v := by
      have l : last k z u.state.history = last (p z) z u.state.history := by
        simp [init.1,last,e]
      rw [equivalent f k (p z) u ⟨i,r.b.deal,z,.pay d⟩ l]
      simp only [stage,deal,bne_self_eq_false,atPay f a]
      rfl
    have inv : Preserved r m v := by
      refine ⟨init.1,init.2.1,?_⟩
      simp only [v,Outcomes.append,consume]
      generalize u.state.current.b.units - discharge (p z) u.state y = n
      rw [init.2.2]
    obtain ⟨w,h,g,k⟩ := ih (fun x l => ys x (.tail _ l)) (fun x l => eq x (.tail _ l)) v inv
    have w1 := step b (p z) db rfl
    have w2 := step c (s z) dc (eq _ (.head _)).symm
    exact ⟨w,by simp only [play,Option.bind,w1,h],by simp only [play,Option.bind,w2,g],k⟩

theorem paired {q m b c p s} (h : Facts q m) (db : ConsistentDates b m q.date)
    (dc : ConsistentDates c m q.date)
    (e : ∀ t ∈ points q, seen (p t) t m = seen (s t) t m) :
    ∃ u, Course (addMail q b) p u ∧ Course (addMail q c) s u ∧ Preserved q.right m u := by
  obtain ⟨_,_,_,d,a,xs,form,w,ps⟩ := h
  have eachTime (x) (i : x ∈ xs) : x.time ∈ points q := by
    rw [points,form]
    exact .tail _ (List.mem_map_of_mem _ (.tail _ i))
  obtain ⟨u,l,k,f⟩ := tailRun (r:=q.right) ps db dc (fun x i => e _ (eachTime x i))
    ⟨Fiction.opened q.right m,[]⟩ ⟨rfl,rfl,rfl⟩
  refine ⟨u,?_,?_,f⟩
  all_goals
    simp only [Course,addMail,form,start,play,initial,Option.bind,stage,next,beginAt,
      bne_self_eq_false,if_false,and_self,if_true]
    first | change play b p ((transfer (beginAt q.right) m d a).map (fun v => Book.mk v [])) xs = _
          | change play c s ((transfer (beginAt q.right) m d a).map (fun v => Book.mk v [])) xs = _
    rw [opened w]
    assumption

theorem runs {q m b} (h : Facts q m) (g : Completion q m b) (p : Schedule) :
    ∃ u, Course (addMail q b) p u ∧ Preserved q.right m u := by
  obtain ⟨u,a,_,k⟩ := paired (p:=p) (s:=p) h g.2.2.2.1 g.2.2.2.1 (fun _ _ => rfl)
  exact ⟨u,a,k⟩

end Dogma.Cession.Mail.WithoutLetter.Common.FormerFull
