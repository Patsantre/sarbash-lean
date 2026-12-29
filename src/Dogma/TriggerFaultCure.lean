import Dogma.TriggerFault



set_option autoImplicit false

namespace Dogma.Guarantee.Call.Trigger.Fault

def repairs (h : History) (t : Moment) := h.fixes.filter fun e => e.time.through t

def separate (h : History) (t : Moment) :=
  Trace.ordered (repairs h t) && (repairs h t).all fun a =>
    (slice h.c t).all fun b => a.uid != b.uid

def Consistent (h : History) (t : Moment) :=
  Trace.Admissible (repairs h t) ∧
  ∀ a ∈ repairs h t, ∀ b ∈ slice h.c t, a.uid ≠ b.uid

theorem separate_iff (h t) : separate h t = true ↔ Consistent h t := by
  simp [separate,Consistent,List.all_eq_true,Trace.ordered_iff]

def corrected (h : History) (t : Moment) :=
  (repairs h t).any fun a =>
    a.deal == h.c.debt.deal && a.what == h.lot && h.found.earlier a.time

def Correction (h : History) (t : Moment) :=
  ∃ a ∈ h.fixes, a.time.through t = true ∧ a.deal = h.c.debt.deal ∧
    a.what = h.lot ∧ h.found.earlier a.time = true

theorem corrected_iff (h t) : corrected h t = true ↔ Correction h t := by
  simp [corrected,repairs,Correction,List.any_eq_true,List.mem_filter,and_assoc]

inductive State where | cured | outstanding deriving DecidableEq, Repr



def state (h : History) (t : Moment) (s : State) : Evidence :=
  match quality h t with
  | .yes =>
    if !separate h t || h.fixesComplete == Evidence.conflict then .conflict
    else if corrected h t then
      match s with | .cured => .yes | .outstanding => .no
    else if h.fixesComplete == Evidence.yes then
      match s with | .cured => .no | .outstanding => .yes
    else .unknown
  | e => e

def Cured (h : History) (t : Moment) :=
  Defective h t ∧ Consistent h t ∧ h.fixesComplete ≠ .conflict ∧ Correction h t

def Outstanding (h : History) (t : Moment) :=
  Defective h t ∧ Consistent h t ∧ h.fixesComplete = .yes ∧ ¬ Correction h t

theorem cured_iff (h t) : state h t .cured = .yes ↔ Cured h t := by
  simp only [Cured,← quality_iff,← separate_iff,← corrected_iff,state]
  cases quality h t <;> try simp
  cases separate h t <;> cases h.fixesComplete <;> cases corrected h t <;> decide

theorem outstanding_iff (h t) : state h t .outstanding = .yes ↔ Outstanding h t := by
  simp only [Outstanding,← quality_iff,← separate_iff,← corrected_iff,state]
  cases quality h t <;> try simp
  cases separate h t <;> cases h.fixesComplete <;> cases corrected h t <;> decide

theorem after_cure {h t} (done : state h t .cured = .yes) :
    quality h t = .yes ∧ state h t .outstanding = .no := by
  obtain ⟨q,s,n,f⟩ := (cured_iff ..).mp done
  have y := (quality_iff ..).mpr q
  exact ⟨y, by simp [state,y,(separate_iff ..).mpr s,n,(corrected_iff ..).mpr f]⟩

theorem alternatives {h t} (yes : quality h t = .yes) (ok : Consistent h t)
    (full : h.fixesComplete = .yes) :
    (state h t .cured = .yes ∧ state h t .outstanding = .no) ∨
    (state h t .cured = .no ∧ state h t .outstanding = .yes) := by
  cases v : corrected h t <;> simp [state,yes,(separate_iff ..).mpr ok,full,v]



theorem no_premature {h t} (done : state h t .cured = .yes) :
    ∃ e ∈ h.c.receipts, ∃ a ∈ h.fixes, e.uid = h.lot ∧ a.what = e.uid ∧
      e.deal = a.deal ∧ e.time.earlier a.time = true ∧ a.time.through t = true := by
  obtain ⟨⟨_,_,⟨e,i,k,q,b,_⟩,_⟩,_,_,a,j,u,d,l,r⟩ := (cured_iff ..).mp done
  refine ⟨e,i,a,j,k,l.trans k.symm,q.1.trans d.symm,?_,u⟩
  simp only [Moment.through_iff,Moment.before_iff] at b r ⊢
  omega

theorem shorter_slice (c : Context) (d t : Moment) (le : d.through t = true) :
    (slice c t).filter (fun e => e.time.through d) = slice c d := by
  unfold slice before
  change (c.receipts.filter fun e => e.time.through t).filter
    (fun e => e.time.through d) = c.receipts.filter (fun e => e.time.through d)
  induction c.receipts with
  | nil => rfl
  | cons e es ih =>
    have sub : e.time.through d = true → e.time.through t = true := by
      simp only [Moment.through_iff] at le ⊢
      omega
    cases x : e.time.through d with
    | true => simp [x,sub x,ih]
    | false => cases z : e.time.through t <;> simp [x,z,ih]



theorem current_implies_late {h t} (cur : delay h t .current = .yes) :
    delay h t .deadline = .yes := by
  obtain ⟨late,free,a,ct,amt⟩ := (delay_iff ..).mp cur
  change count h.c t = some a at ct
  have le : h.c.due.through t = true := by simp [Moment.through,late]
  obtain ⟨full,valid,bal⟩ := (count_iff ..).mp ct
  have sub := Trace.ordered_subset valid (fun e => e.time.through h.c.due)
  rw [shorter_slice _ _ _ le] at sub
  have eq := (balance_iff ..).mpr bal
  have mono := decreasing h.c.debt h.c.receipts h.c.due t le
  rw [eq] at mono
  exact (delay_iff ..).mpr ⟨late,free,_,(count_iff ..).mpr
    ⟨full,sub,(balance_iff ..).mp rfl⟩,Nat.lt_of_lt_of_le amt mono⟩

end Dogma.Guarantee.Call.Trigger.Fault
