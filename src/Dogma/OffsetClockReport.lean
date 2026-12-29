import Dogma.OffsetClockDays
import Dogma.InstalmentDays
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Offset.Clock
open Register Register.Audit

inductive Failure where
  | sentBeforeOpen | receivedBeforeSent | rightUnavailable | paidBeforeOpen
  | paymentOutOfOrder | zero | excess
  deriving Repr, DecidableEq

def hurdles (t : Terms) : List (Failure × Bool) :=
  [(.sentBeforeOpen,(fromLife start).through t.sent),
   (.receivedBeforeSent,t.sent.through t.receipt),
   (.rightUnavailable,t.available.through t.receipt),
   (.paidBeforeOpen,(fromLife start).earlier (fromLife (payment t))),
   (.paymentOutOfOrder,(fromLife (payment t)).earlier (fromLife (booking t))),
   (.zero,decide (0<t.amount)),(.excess,decide (t.amount≤t.debt))]

def issues (t : Terms) := ((hurdles t).filter fun a => !a.2).map Prod.fst

theorem faults (t y) : y ∈ issues t ↔ (y,false) ∈ hurdles t := by
  simp only [issues,List.mem_map,List.mem_filter,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨x,b⟩,⟨m,e⟩,rfl⟩
    change b=false at e
    exact e ▸ m
  exact fun h => ⟨(_,false),⟨h,rfl⟩,rfl⟩

theorem applies (t) : issues t=[] ↔ Regular t := by
  have check (xs : List (Failure × Bool)) :
      ((xs.filter fun a => !a.2).map Prod.fst=[] ↔ xs.all Prod.snd=true) := by
    induction xs with
    | nil => simp
    | cons z zs ih =>
      cases z with
      | mk u b => cases b <;> simp [List.filter_cons,ih]
  rw [issues,check]
  simp only [hurdles,List.all,Bool.and_eq_true,decide_eq_true_eq,and_true]
  exact ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩,
    fun h => ⟨h.first,h.sent,h.active,h.pay,h.order,h.amount,h.fits⟩⟩

def span (t : Terms) := (List.range t.postDay).map Nat.succ
theorem span_iff (t d) : d ∈ span t ↔ 1≤d ∧ d≤t.postDay := by
  simp only [span,List.mem_map,Overdue.Parts.range]
  constructor
  · rintro ⟨i,h,rfl⟩;omega
  · intro v;exact ⟨d-1,by omega,by omega⟩

def written (t : Terms) (d : Nat) := (oldDay t d).isSome
theorem written_iff (t d) : written t d=true ↔ Written t d := by
  unfold written oldDay Written
  cases Revision.Integrated.evaluate (old t d) Revision.Integrated.journal <;>
    simp [Except.toOption]

private def agreed (v : Nat × Nat × Nat × Nat) (x : Option Observation) :=
  match x with
  | none => false
  | some (a,b,c,d,f) =>
    a==v.1 && b==v.2.1 && c==v.2.2.1 && d==v.2.2.1 && f.isNone
theorem agreed_iff (v x) : agreed v x=true ↔ x=some (readAs v) := by
  obtain ⟨a,b,c,d⟩ := v
  cases x with
  | none => simp [agreed]
  | some p =>
    obtain ⟨i,j,k,l,f⟩ := p
    simp [agreed,readAs,Option.isNone_iff_eq_none,and_assoc]

def coincide (t : Terms) (d : Nat) :=
  match oldDay t d with
  | none => false
  | some a => agreed a (on t (evening t d)) && decide (a.2.2.2=0)

theorem copied (t) (h : Regular t) :
    (span t).all (coincide t)=true ↔ Shared t := by
  have check (d) : coincide t d=true ↔
      ∃ v, oldDay t d=some v ∧ on t (evening t d)=some (readAs v) ∧ v.2.2.2=0 := by
    cases a : oldDay t d <;> simp [coincide,a,agreed_iff]
  rw [List.all_eq_true]
  constructor
  · intro a d l u
    obtain ⟨v,k,r,_⟩ := (check _).mp (a _ ((span_iff ..).mpr ⟨l,u⟩))
    exact ⟨v,k,r⟩
  intro shared d mem
  obtain ⟨l,u⟩ := (span_iff ..).mp mem
  obtain ⟨v,k,r⟩ := shared d l u
  have complete := ((allDays _ h).mp shared).1
  have ok := complete _ (by omega) (Nat.le_refl _)
  refine (check _).mpr ⟨v,k,r,?_⟩
  rw [((projection _ h (whole t h ok).1 _ _).mp k).2]
  unfold priorValue; split <;> try rfl
  split <;> rfl

inductive Finding where
  | outside (why : List Failure)
  | undemonstrated (dates : List Nat)
  | collision
  | differs
  | sameDays
  | sameInstants
  deriving DecidableEq, Repr

def unmatched (t : Terms) := (span t).filter fun d => !(written t d)
def compare (t : Terms) :=
  if issues t≠[] then Finding.outside (issues t)
  else if unmatched t≠[] then .undemonstrated (unmatched t)
  else if t.receipt=fromLife (payment t) then .collision
  else if t.receipt=fromLife (booking t) then .sameInstants
  else if (span t).all (coincide t) then .sameDays else .differs

theorem settled (t) : unmatched t=[] ↔ Complete t := by
  have h (l : List Nat) :
      (l.filter fun d => !written t d)=[] ↔ ∀ d ∈ l, Written t d := by
    induction l with
    | nil => simp
    | cons d ds a =>
      simp only [List.filter_cons,List.forall_mem_cons,←written_iff]
      cases written t d <;> simp [a,written_iff]
  rw [unmatched,h]
  simp only [span_iff,Complete,and_imp]

theorem agreement (t) (h : Regular t) (ok : Complete t) :
    (compare t=.sameInstants ↔ ∀ d, on t d=some (postedAt t d)) ∧
    (compare t=.sameDays ↔ Shared t ∧ ¬Sync t) ∧
    (compare t=.collision ↔ t.receipt=fromLife (payment t)) ∧
    (compare t=.differs ↔ ¬Shared t ∧ t.receipt≠fromLife (payment t)) := by
  have le := days t h
  have endOK := ok _ (by omega) (Nat.le_refl _)
  have rel := h.order
  have earlier := (Moment.before_iff ..).mp rel
  rw [exactTime t h endOK]
  simp only [compare,(applies _).mpr h,(settled _).mpr ok,ne_eq,not_true_eq_false,if_false,
    copied t h]
  by_cases clash : t.receipt=fromLife (payment t)
  · have ne : ¬Sync t := by intro e;rw [←clash,←e] at earlier; omega
    have bad : ¬Shared t := by
      intro together
      have a := ((allDays _ h).mp together).2.2
      simp [MoneyFirst,ArrivedFirst,clash,Moment.earlier] at a
    simp only [if_pos clash]
    simp [clash,bad,ne]
  by_cases eq : Sync t
  · have same : Shared t := by
      apply (allDays _ h).mpr
      exact ⟨ok,congrArg Moment.day eq,Or.inl (by rw [MoneyFirst,eq];exact rel)⟩
    unfold Sync at eq ⊢
    simp only [if_neg clash,if_pos eq]
    simp [clash,eq,same,show fromLife (booking t)≠fromLife (payment t) by rw [←eq];exact clash]
  unfold Sync at eq ⊢
  simp only [if_neg clash,if_neg eq]
  by_cases joint : Shared t
  · have yes := (copied _ h).mpr joint
    simp only [if_pos yes]
    simp [clash,eq,joint]
  have no : (span t).all (coincide t)≠true := fun a => joint ((copied _ h).mp a)
  simp only [if_neg no]
  simp [clash,eq,joint]
end Dogma.Offset.Clock
