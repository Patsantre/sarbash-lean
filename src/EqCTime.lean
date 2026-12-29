import EqCLimit
set_option autoImplicit false
namespace Compare.C
open Life Life.Model
open Obligations.Surety (Moment Reply DemandFacts Route)

def stamp (e : Event) : Moment := ⟨e.day,e.order+1⟩
def pre (e : Event) : Moment := ⟨e.day,e.order⟩
def width : List Event → Nat
  | [] => 0
  | x :: xs => max (x.order+1) (width xs)
def endDay (h : History) : Moment := ⟨h.asOf,width h.events⟩

theorem earlier (x y : Event) : (stamp x).before (stamp y) = Life.before x y := by
  apply Bool.eq_iff_iff.mpr
  simp [stamp,Moment.before,Life.before,Nat.succ_lt_succ_iff]

theorem strict (x y : Event) :
    (pre y).before (stamp x) = false ↔ Life.before x y = true := by
  simp [pre,stamp,Moment.before,Life.before]
  simp only [Day] at *
  omega

theorem inside {e : Event} {xs : List Event} (m : e ∈ xs) : e.order+1 ≤ width xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [width]
    rcases List.mem_cons.mp m with rfl | more
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih more) (Nat.le_max_right ..)

theorem closed {h : History} {e : Event} (m : e ∈ h.events) :
    (endDay h).before (stamp e) = false ↔ e.day ≤ h.asOf := by
  have le := inside m
  simp [endDay,stamp,Moment.before]
  omega

theorem prefixOf (front tail : List Event) (e : Event)
    (fresh : ∀ p ∈ front, p.id ≠ e.id) :
    (front ++ e :: tail).takeWhile (fun x => x.id != e.id) = front := by
  induction front with
  | nil => simp [List.takeWhile]
  | cons x xs ih =>
    have ne := fresh x (by simp)
    have b : (x.id != e.id) = true := by simp [ne]
    simp [List.takeWhile,b,ih (fun p m => fresh p (by simp [m]))]

theorem prior_exact {h : History} (v : Timeline.Valid h.terms h.events)
    {front tail : List Event} {q : Event} (eq : h.events = front ++ q :: tail) :
    prior h q = ⟨h.terms,q.day,front⟩ ∧
    ∀ x ∈ front, (pre q).before (stamp x) = false := by
  have row := v.atRow _ _ _ eq
  exact ⟨by simp [prior,eq,prefixOf front tail q row.fresh],
    fun x m => (strict x q).mpr (row.ordered x m)⟩

theorem splitAtRow {x : Event} {xs : List Event} (hx : x ∈ xs) :
    ∃ f t, xs = f ++ x :: t := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact ⟨[],as,rfl⟩
    · obtain ⟨f,t,rfl⟩ := ih h
      exact ⟨a::f,t,rfl⟩

theorem call_time {i : Input} {a : Answer} (ok : evaluate i = .ok a)
    {c : Hearing} (hc : a.call = some c) {l : Link} (lk : i.rules.link = some l) :
    ∃ front tail, a.h.events = front ++ c.request.sent :: tail ∧
      c.preceding = ⟨a.h.terms,c.request.sent.day,front⟩ ∧
      (∀ x ∈ front, (pre c.request.sent).before (stamp x) = false) ∧
      c.target = some l ∧ c.request.sent.id = l.call ∧
      ∃ b s x, Ledger.evaluate c.preceding (ledger c.preceding i.rules) = .ok b ∧
        Surety.evaluate c.preceding (facts c.preceding i.rules b false) = .ok s ∧
        Linked c.preceding s l ∧ side s l.forWhom = some x ∧ x.person = l.forWhom ∧
        c.position = some x ∧ c.assessment = some (estimate i.rules b s x) ∧
        c.within = (estimate i.rules b s x).within c.request.amount := by
  have d := (graph _ _).mp ok
  obtain ⟨b,s,x,_,mem,_,ph,led,_,_,cov,t,ci,links,who,pe,pos,est,ver⟩ :=
    atHearing d hc (by rw [d.reading]; exact lk)
  obtain ⟨front,tail,eq⟩ := splitAtRow (List.mem_filter.mp mem).1
  have pr := prior_exact (Timeline.prepared d.prepared).valid eq
  rw [d.reading] at led cov est ver
  exact ⟨front,tail,eq,ph.trans pr.1,pr.2,t,ci.symm,b,s,x,led,cov,links,who,pe,pos,est,ver⟩


def elapsed (day : Nat) (closing : Bool) (last : Nat) : Bool :=
  if closing then decide (last ≤ day) else decide (last < day)

theorem clock (day last : Nat) (closing : Bool) :
    elapsed day closing last = Surety.elapsed day closing last := by
  cases closing <;> simp [elapsed,Surety.elapsed]
  apply Bool.eq_iff_iff.mpr
  simp [Day]
  omega

def timeout (day : Nat) (close : Bool) (last : Nat) (event : Option Nat) : Bool :=
  elapsed day close last && !(event.any (fun e => decide (e ≤ last)))

theorem timeout_full (day : Nat) (close : Bool) (last : Nat) (e : Option Nat) :
    some (timeout day close last e) = Surety.missed day close .full last e := by
  unfold timeout Surety.missed
  rw [clock]
  cases e.any (fun d => decide (d ≤ last)) <;>
    cases Surety.elapsed day close last <;> rfl

def oldReply (delivered : Bool) (refusal silence : Option Bool) : Option Reply :=
  if !delivered then some .notRequested
  else if refusal == some true then some .refused
  else if silence == some true then some .reasonableTimeExpired
  else if refusal == some false && silence == some false then some .pending
  else none

theorem translatedReply (delivered : Bool) (r s : Option Bool) :
    (oldReply delivered r s).map (fun x => Route.subsidiary.ready ⟨x,0,false⟩) =
    (if delivered then Surety.either r s else some false) := by
  cases delivered <;> cases r <;> cases s <;> repeat' first | rfl | cases ‹Bool›

def oldStage (day : Nat) (close : Bool) (reading : Surety.Reading)
    (v : Surety.Frame) (who : Nat) : Option Reply :=
  let relevant := v.demand.any (fun d => d.person == who)
  let select := fun (cl : Surety.Clock) => match cl with
    | .dispatch => v.answerSent
    | .receipt => v.answerReceived
  let refusal := if (select reading.refusal).isSome then
      v.answerSent.bind (fun e => match e.fact with | .replySent _ b => some b | _ => none)
    else some false
  let silence := v.answerBy.map fun d =>
    timeout day close d.last ((select reading.reply).map Event.day)
  oldReply (relevant && v.delivered.isSome) refusal silence

theorem stage_correct (day : Nat) (p : Surety.Premises) (full : p.observed = .full)
    (v : Surety.Frame) (who : Nat) :
    (oldStage day p.endOfDay p.reading v who).map
       (fun x => Route.subsidiary.ready ⟨x,0,false⟩) =
      (Surety.response day p v who).ground := by
  have sel (cl : Surety.Clock) :
      (match cl with
       | .dispatch => v.answerSent
       | .receipt => v.answerReceived) = Surety.point cl v.answerSent v.answerReceived := by
    cases cl <;> rfl
  have sil : (v.answerBy.map fun d =>
      timeout day p.endOfDay d.last ((Surety.point p.reading.reply v.answerSent v.answerReceived).map Event.day)) =
      Surety.silence day p v p.reading.reply := by
    cases h : v.answerBy with
    | none => simp [Surety.silence,h]
    | some d => simp [Surety.silence,h,timeout_full,full]
  have comp : Surety.complete day p = true := by simp [Surety.complete,full]
  unfold oldStage
  rw [translatedReply]
  simp only [sel,sil,Surety.response,Surety.refused,Surety.denial,comp,Surety.recorded]
  cases v.demand.any (fun d => d.person == who) <;> cases v.delivered.isSome <;> rfl

end Compare.C
