import Dogma.NoticeActPieces




set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Repeat.NoticeService.ByAct.Crossing
open NoticeThing (Transfer Mail)
open Accepted.Completion (Scope)
open Parts (Part acts keys total select)



def finish (u : Moment) : List Part → Moment
  | [] => u
  | p::ps => let w := finish u ps
             if w.earlier p.reply.time then p.reply.time else w

theorem last_iff (u : Moment) (ps : List Part) (t : Moment) : (finish u ps).through t=true ↔
    u.through t=true ∧ ∀ p ∈ ps, p.reply.time.through t=true := by
  induction ps with
  | nil => simp [finish]
  | cons p ps ih =>
    have e (a b : Moment) :
        (if a.earlier b then b else a).through t=true ↔
        a.through t=true ∧ b.through t=true := by
      split <;> simp only [Moment.before_iff,Moment.through_iff] at * <;> omega
    rw [finish,e,ih]
    simp only [List.forall_mem_cons]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,c,b⟩,fun ⟨a,c,b⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem attained (u ps) : finish u ps=u ∨ ∃ p∈ps,finish u ps=p.reply.time := by
  induction ps with
  | nil => exact .inl rfl
  | cons p ps ih =>
    simp only [finish]
    split
    · exact .inr ⟨p,List.mem_cons_self ..,rfl⟩
    rcases ih with h | ⟨a,m,h⟩
    · exact .inl h
    exact .inr ⟨a,List.mem_cons_of_mem _ m,h⟩

theorem unchanged (u ps) : finish u ps=u ↔ ∀ p∈ps,p.reply.time.through u=true := by
  constructor
  · intro h
    have le : (finish u ps).through u = true := by rw [h]; simp [Moment.through]
    exact ((last_iff ..).mp le).2
  intro h
  have a := (last_iff u ps u).mpr ⟨by simp [Moment.through],h⟩
  have b := ((last_iff u ps (finish u ps)).mp (by simp [Moment.through])).1
  cases e : finish u ps with
  | mk d i =>
    rw [e] at a b
    cases u
    simp only [Moment.through_iff] at a b
    simp only [Moment.mk.injEq]
    omega

def since (v : Scope) (x : Transfer) (ps : List Part) :=
  match v with
  | .delivery => x.time
  | .decision _ => finish x.record.decision.time ps

def clear (x : Transfer) (t : Moment) (p : Part) :=
  let b := x.file.debt
  let a := p.goods.act
  let d := p.reply
  p.goods.received && !p.faulty &&
  Standard.response .alternative x.record.order.atPlace p.goods.place == .yes &&
  d.deal == b.deal && d.what.byWhom == b.creditor && d.what.debt == b.key &&
  d.what.forEvent == a.uid && d.what.finalReceipt == .yes &&
  a.time.earlier d.time && d.time.through x.record.order.due && d.time.through t

def Taken (x : Transfer) (t : Moment) (p : Part) :=
  p.goods.received = true ∧ p.faulty = false ∧
  Standard.Allowed .alternative x.record.order.atPlace p.goods.place ∧
  p.reply.deal = x.file.debt.deal ∧ p.reply.what.byWhom = x.file.debt.creditor ∧
  p.reply.what.debt = x.file.debt.key ∧ p.reply.what.forEvent = p.goods.act.uid ∧
  p.reply.what.finalReceipt = .yes ∧ p.goods.act.time.earlier p.reply.time = true ∧
  p.reply.time.through x.record.order.due = true ∧ p.reply.time.through t = true

theorem clear_iff (x t p) : clear x t p = true ↔ Taken x t p := by
  simp [clear,Taken,and_assoc,Standard.correct_iff]

def allowed (ok : Evidence) (x : Transfer) (t : Moment) : List Part → Bool
  | [] => true
  | p::ps =>
    let parts := p::ps
    ok == .yes && concrete x.file.debt &&
    x.record.order.claim == x.file.debt && x.record.awards.isEmpty &&
    EventKeys.distinct (keys x parts) &&
    Personal.Promise.Natural.proper x.file x.time (acts parts ++ [x.act]) &&
    parts.all (clear x t) && total x parts == x.file.debt.units

def History (x : Transfer) (t : Moment) (ps : List Part) :=
  x.record.order.claim = x.file.debt ∧ x.record.awards = [] ∧ EventKeys.Unique (keys x ps) ∧
  Personal.Promise.Natural.History x.file x.time (acts ps ++ [x.act]) ∧
  (∀ p ∈ ps, Taken x t p) ∧ ∃ n, Received x.file.debt x.time (acts ps) n ∧
    n + x.act.what.units = x.file.debt.units

def Fit (ok : Evidence) (x : Transfer) (t : Moment) : List Part → Prop
  | [] => True
  | p::ps => ok = .yes ∧ Kind x.file.debt ∧ History x t (p::ps)

theorem allowed_iff (ok) (x : Transfer) (t ps) : allowed ok x t ps=true ↔ Fit ok x t ps := by
  have empty : x.record.awards.isEmpty = true ↔ x.record.awards = [] := by
    cases x.record.awards <;> simp [List.isEmpty]
  cases ps <;> simp only [allowed,Fit,Bool.and_eq_true,History,kinds,beq_iff_eq,empty,
    EventKeys.distinct_iff,Personal.Promise.Natural.history_iff,List.all_eq_true,
    clear_iff,←received_iff,exists_eq_left',total,and_assoc,iff_true]

theorem serial (ok) (x : Transfer) (t ps) (seen : x.time.through t=true) :
    Pieces.Fit ok x ps ↔ Fit ok x t ps ∧ ∀ p∈ps,p.reply.time.earlier x.time=true := by
  have eq (p : Part) : Parts.Taken x p ↔ Taken x t p ∧ p.reply.time.earlier x.time=true := by
    unfold Parts.Taken Taken
    constructor
    · rintro ⟨a,b,c,d,e,f,g,h,i,j,k⟩
      exact ⟨⟨a,b,c,d,e,f,g,h,i,j,by
        simp only [Moment.through_iff,Moment.before_iff] at seen k ⊢
        omega⟩,k⟩
    exact fun ⟨⟨a,b,c,d,e,f,g,h,i,j,_⟩,k⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k⟩
  cases ps with
  | nil => simp [Pieces.Fit,Fit]
  | cons a l =>
    simp only [Pieces.Fit,Fit,Pieces.History,History,eq]
    constructor
    · rintro ⟨o,k,g,b,c,d,e,f⟩
      exact ⟨⟨o,k,g,b,c,d,fun p m => (e p m).1,f⟩,fun p m => (e p m).2⟩
    exact fun ⟨⟨o,k,g,b,c,d,e,f⟩,h⟩ => ⟨o,k,g,b,c,d,fun p m => ⟨e p m,h p m⟩,f⟩

end Dogma.Repeat.NoticeService.ByAct.Crossing
