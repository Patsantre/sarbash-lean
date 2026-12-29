import Dogma.LaterPapers



set_option autoImplicit false
namespace Dogma.Personal.LaterPapers
open Transfer Papers.Listing

def byMethod : Rule → Service → Bool
  | .usual _, _ => true
  | .agreed a, e => e.act.time.earlier a.pact.agreed || a.way.isNone || a.way == some e.way

def Conforms (r : Rule) (e : Service) : Prop :=
  match r with
  | .usual _ => True
  | .agreed a => a.pact.agreed.through e.act.time = true → ∀ w, a.way = some w → e.way = w

theorem byMethod_iff (r e) : byMethod r e = true ↔ Conforms r e := by
  cases r with
  | usual _ => simp [byMethod,Conforms]
  | agreed a =>
    cases k : a.way <;> cases h : e.act.time.earlier a.pact.agreed <;>
      simp [byMethod,Conforms,← notBefore,k,h] <;> exact eq_comm

def acts (x : Input) := x.events.map Service.act
def accepted (x : Input) (r : Rule) := (x.events.filter (byMethod r)).map Service.act


def check (x : Input) (z : Result) (t : Moment) :=
  z.date.through t && t.through x.b.cut && x.recorded == .yes &&
    valid {x.b with cut := t} x.view x.file (acts x)

def Filed (x : Input) (z : Result) (t : Moment) :=
  z.date.through t = true ∧ t.through x.b.cut = true ∧ x.recorded = .yes ∧
  x.file.complete = .yes ∧ EventKeys.Unique (x.file.papers.map Sheet.id) ∧
  (∀ p ∈ x.file.papers, matching x.b p = true) ∧ required x.view x.file ≠ [] ∧
  Trace.Admissible (visible x.b (acts x) t) ∧
  ∀ e ∈ visible x.b (acts x) t, e.uid ≠ x.b.payment.paid.delivery.uid

theorem check_iff (x z t) : check x z t = true ↔ Filed x z t := by
  simp only [check,Filed,valid,Bool.and_eq_true,beq_iff_eq,EventKeys.distinct_iff,
    Trace.ordered_iff,decide_eq_true_eq,List.all_eq_true,bne_iff_ne,and_assoc]
  rfl

def Handed (x : Input) (z : Result) (r : Rule) (t : Moment) (p : Sheet) : Prop :=
  ∃ e ∈ x.events, e.act.time.through t = true ∧ e.act.deal = x.b.payment.primary.b.deal ∧
    proper x.b z p e.act ∧ Conforms r e

theorem handed_iff (x z r t p) :
    (∃ v ∈ accepted x r, v.time.through t = true ∧
      v.deal = x.b.payment.primary.b.deal ∧ proper x.b z p v) ↔ Handed x z r t p := by
  constructor
  · rintro ⟨v,m,tv,deal,h⟩
    obtain ⟨e,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,c⟩ := List.mem_filter.mp k
    exact ⟨e,i,tv,deal,h,(byMethod_iff ..).mp c⟩
  · rintro ⟨e,i,tv,deal,h,c⟩
    exact ⟨e.act,List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨i,(byMethod_iff ..).mpr c⟩,rfl⟩,
      tv,deal,h⟩

def Needed (x : Input) (p : Sheet) :=
  p ∈ x.file.papers ∧ relevant x.view p.testifies = true

def pending (x : Input) (z : Result) (r : Rule) (t : Moment) :=
  rest x.b z x.view x.file (accepted x r) t

theorem pending_iff (x z r t p) : p ∈ pending x z r t ↔ Needed x p ∧ ¬ Handed x z r t p := by
  rw [pending,missing,handed_iff,Needed,and_assoc]



def Remainder (x : Input) (z : Result) (r : Rule) (t : Moment) (ps : List Sheet) :=
  ∃ keep : Sheet → Bool, (∀ p, keep p = true ↔ ¬ Handed x z r t p) ∧
    (required x.view x.file).filter keep = ps

theorem remainder_iff (x z r t ps) : pending x z r t = ps ↔ Remainder x z r t ps := by
  let keep := fun p => !((visible x.b (accepted x r) t).any (fun e => decide (proper x.b z p e)))
  have spec (p : Sheet) : keep p = true ↔ ¬ Handed x z r t p := by
    rw [← handed_iff]
    have flip (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
    simp only [keep,flip]
    simp [visible,List.any_eq_true,List.mem_filter,and_assoc,not_and]
  constructor
  · exact fun h => ⟨keep,spec,h⟩
  · rintro ⟨k,prop,h⟩
    have eq : k = keep := funext fun p => Bool.eq_iff_iff.mpr ((prop p).trans (spec p).symm)
    subst k
    exact h

structure Snapshot where
  duty : Duty
  rule : Rule
  left : List Sheet
  deriving Repr, DecidableEq

def state (x : Input) (t : Moment) : Option Snapshot :=
  (arise x.b).bind fun d =>
    if check x d.right t then
      (select x d.right t).map fun r => ⟨d,r,pending x d.right r t⟩
    else none

def History (x : Input) (t : Moment) (s : Snapshot) :=
  FoundedDuty x.b s.duty ∧ Filed x s.duty.right t ∧ Governs x s.duty.right t s.rule ∧
  Remainder x s.duty.right s.rule t s.left

theorem state_iff (x t s) : state x t = some s ↔ History x t s := by
  unfold state History
  rw [Option.bind_eq_some,← arise_iff,← check_iff,← select_iff,← remainder_iff]
  constructor
  · rintro ⟨d,h,k⟩
    split at k
    · rename_i g
      obtain ⟨r,u,rfl⟩ := Option.map_eq_some.mp k
      exact ⟨h,g,u,rfl⟩
    · cases k
  · cases s
    dsimp only
    rintro ⟨h,k,u,rfl⟩
    exact ⟨_,h,by rw [if_pos k,u]; rfl⟩

theorem left_iff (x t s p) (h : state x t = some s) :
    p ∈ s.left ↔ Needed x p ∧ ¬ Handed x s.duty.right s.rule t p := by
  rw [← (remainder_iff ..).mpr ((state_iff ..).mp h).2.2.2,pending_iff]

def late (s : Snapshot) (t : Moment) (p : Sheet) :=
  s.rule.limit.earlier t && decide (p ∈ s.left)

theorem late_iff (x t s p) (h : state x t = some s) :
    late s t p = true ↔ s.rule.limit.earlier t = true ∧ Needed x p ∧
      ¬ Handed x s.duty.right s.rule t p := by
  rw [late,Bool.and_eq_true,decide_eq_true_eq,left_iff _ _ _ _ h]

theorem unchanged (x : Input) (t : Moment) (a : Term) (h : t.earlier a.pact.agreed = true) :
    state {x with agreement := some a} t = state {x with agreement := none} t := by
  simp only [state,prior _ _ _ _ h]
  rfl

theorem stillHanded (x z t p) (a : Term)
    (old : t.earlier a.pact.agreed = true) (h : Handed x z (.usual x.ordinary) t p)
    (u : Moment) (le : t.through u = true) : Handed x z (.agreed a) u p := by
  obtain ⟨e,m,d,b,c,_⟩ := h
  refine ⟨e,m,?_,b,c,?_⟩
  · simp only [Moment.through_iff] at d le ⊢
    omega
  · intro later
    simp only [Moment.through_iff,Moment.before_iff] at d later old
    omega

theorem usualActs (x : Input) (u : Moment) : accepted x (.usual u) = acts x := by
  unfold accepted acts
  induction x.events <;> simp [byMethod, *]

theorem ordinaryRule (x t s) (h : state x t = some s) (absent : x.agreement = none) :
    s.rule = .usual x.ordinary := by
  have g := ((state_iff ..).mp h).2.2.1
  cases r : s.rule <;> simp [Governs,r,absent] at g ⊢
  exact g.2.symm

theorem sameDuty (x t u s w) (h : state x t = some s) (a : state x u = some w) :
    s.duty = w.duty := by
  have l := (arise_iff ..).mpr ((state_iff ..).mp h).1
  have r := (arise_iff ..).mpr ((state_iff ..).mp a).1
  exact Option.some.inj (l.symm.trans r)


theorem usualList (x : Input) (s : Snapshot) (h : state x x.b.cut = some s)
    (u : s.rule = .usual x.ordinary) :
    dossier x.b x.view x.file (acts x) = some (s.duty.right,.remaining s.left) := by
  obtain ⟨⟨a,c,l,m,q,_⟩,k,_,p⟩ := (state_iff ..).mp h
  have v := (check_iff ..).mpr k
  simp only [check,Bool.and_eq_true] at v
  refine (known ..).mpr ⟨(Papers.convey_iff ..).mpr ⟨a,c,l,m⟩,q,v.2,?_⟩
  simpa only [pending,u,usualActs] using (remainder_iff ..).mpr p

theorem pairComplete (x t s) (first second : Sheet) (h : state x t = some s)
    (pair : required x.view x.file = [first,second]) :
    s.left = [] ↔ Handed x s.duty.right s.rule t first ∧ Handed x s.duty.right s.rule t second := by
  obtain ⟨keep,spec,k⟩ := ((state_iff ..).mp h).2.2.2
  rw [← k,pair]
  have off (p : Sheet) : keep p = false ↔ Handed x s.duty.right s.rule t p := by
    rw [← Bool.not_eq_true,spec,Classical.not_not]
  rw [← off,← off]
  cases a : keep first <;> cases b : keep second <;> simp [a,b]



theorem mainAndPledge (x t s) (a p : Sheet) (k : Key) (ok : state x t = some s)
    (view : x.view = .exposition) (pair : x.file.papers = [a,p])
    (main : a.testifies = .main) (extra : p.testifies = .extra k) :
    a.id ≠ p.id ∧ s.duty.right.terms.security = some k ∧
    required x.view x.file = [a,p] ∧
    (s.left = [] ↔ Handed x s.duty.right s.rule t a ∧ Handed x s.duty.right s.rule t p) := by
  obtain ⟨d,⟨_,_,_,_,ids,all,_⟩,_⟩ := (state_iff ..).mp ok
  have terms := (payment _ _ ((arise_iff ..).mpr d)).2.2.2.2.2
  have mem := all p (by simp [pair])
  rw [← EventKeys.distinct_iff,pair] at ids
  have needed : required x.view x.file = [a,p] := by
    simp [required,view,pair,main,extra,relevant]
  refine ⟨?_,?_,needed,pairComplete _ _ _ _ _ ok needed⟩
  · simpa [EventKeys.distinct] using ids
  · simp [matching,extra] at mem
    rw [terms,mem.2]

private theorem filterEnd {α : Type} (f : α → Bool) (xs : List α) (a : α) :
    (xs ++ [a]).filter f = xs.filter f ++ [a].filter f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases k : f x <;> simp [List.filter,k,ih]



theorem laterVisit (x : Input) (t : Moment) (e : Service) (future : t.earlier e.act.time = true) :
    state {x with events := x.events ++ [e]} t = state x t := by
  have hidden : e.act.time.through t = false := by
    rw [← Bool.not_eq_true,← notBefore,future]; decide
  have skip (es : List Visit) : visible x.b (es ++ [e.act]) t = visible x.b es t := by
    simp [visible,filterEnd,hidden]
  have checked (z : Result) : check {x with events := x.events ++ [e]} z t = check x z t := by
    simp only [check,valid,acts,List.map_append,List.map]
    have eq : visible {x.b with cut := t} (x.events.map Service.act ++ [e.act]) t =
        visible {x.b with cut := t} (x.events.map Service.act) t := skip _
    rw [eq]
  have same (z : Result) (r : Rule) :
      pending {x with events := x.events ++ [e]} z r t = pending x z r t := by
    simp only [pending,rest,accepted,filterEnd,List.map_append]
    cases k : byMethod r e <;> simp [k,skip]
  simp only [state,checked,same]
  rfl

end Dogma.Personal.LaterPapers
