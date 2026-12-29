import Dogma.SecondaryPrefixLimits



set_option autoImplicit false
namespace Dogma.Secondary.Correspondence
open Means.Instant

def timely (v : Clock) (e : Answer) (last : Moment) :=
  (date v e).any (fun u => u.through last)

def expired (v : Clock) (c : Call) (es : List Answer) (t : Moment) :=
  c.what.deadline.any (fun u => u.earlier t && !es.any (fun e => timely v e u))

def Overdue (v : Clock) (c : Call) (es : List Answer) (t : Moment) :=
  ∃ last, c.what.deadline=some last ∧ last.earlier t=true ∧
    ¬∃ e∈es, ∃ u,date v e=some u ∧ u.through last=true

theorem withoutAnswer (v c es t) : expired v c es t=true ↔ Overdue v c es t := by
  have flip (x : Bool) : (!x)=true ↔ ¬x=true := by cases x <;> decide
  have k (e last) : timely v e last=true ↔ ∃ u, date v e=some u ∧ u.through last=true := by
    cases h : date v e <;> simp [timely,h,Option.any]
  cases h : c.what.deadline <;>
    simp only [expired,Overdue,h,Option.any,Bool.and_eq_true,flip,List.any_eq_true,k] <;> simp

def declined (t : Moment) : List Answer → Nat
  | [] => 0
  | e::es => max (denied (some e) t) (declined t es)

theorem refused (t es n) (pos : 0<n) : n≤declined t es ↔
    ∃ e∈es, ∃ u,e.what.received=some u ∧ u.earlier t=true ∧ n≤e.what.refused := by
  induction es with
  | nil => simp [declined,Nat.ne_of_gt pos]
  | cons a es ih =>
    have alt (x y : Nat) : n≤max x y ↔ n≤x ∨ n≤y := by omega
    rw [declined,alt,denial_iff _ _ n pos,ih]
    simp only [Option.some.injEq,List.mem_cons]
    constructor
    · rintro (⟨e,u,h,k⟩|⟨e,m,k⟩)
      · exact ⟨e,.inl h.symm,u,k⟩
      · exact ⟨e,.inr m,k⟩
    · rintro ⟨e,(m|m),u,k⟩
      · exact .inl ⟨e,u,m.symm,k⟩
      · exact .inr ⟨e,m,u,k⟩

def extent (v : Clock) (c : Call) (es : List Answer) (t : Moment) :=
  if expired v c es t then c.what.amount else declined t es

theorem threshold (v c es t n) (p : 0<n) (bound : n≤c.what.amount) :
    n≤extent v c es t ↔ Overdue v c es t ∨
      ∃ e∈es, ∃ u,e.what.received=some u ∧ u.earlier t=true ∧ n≤e.what.refused := by
  rw [←withoutAnswer,←refused t es n p]
  cases h : expired v c es t <;> simp [extent,h,bound]

theorem limit (v c es t) (h : ∀ e∈es,valid c e=true) :
    extent v c es t ≤ c.what.amount := by
  unfold extent
  split
  · exact Nat.le_refl _
  · by_cases p : 0 < declined t es
    · obtain ⟨e,m,_,_,_,k⟩ := (refused _ _ _ p).mp (Nat.le_refl _)
      exact Nat.le_trans k (((valid_iff ..).mp (h e m)).2.2.2.2.2.1)
    omega

theorem legacy (v h t) :
    extent v h.request h.answer.toList t=schedule v h t := by
  cases h with
  | mk c a =>
    have e : expired v c a.toList t=silent v c a t := by
      cases a <;> cases d : c.what.deadline <;>
        simp [expired,timely,silent,d,Option.bind,Option.toList,Option.any]
    have r : declined t a.toList=denied a t := by
      cases a <;> simp [declined,denied,Option.toList]
    simp [extent,schedule,e,r]

def known (e : Answer) (t : Moment) :=
  {e with what:={e.what with received:=e.what.received.filter (fun u => u.through t)}}

def seen (es : List Answer) (t : Moment) :=
  (es.filter fun e => e.time.through t).map fun e => known e t

theorem received (es t r) :
    r∈seen es t ↔ ∃ e∈es, e.time.through t=true ∧ known e t=r := by
  simp [seen,List.mem_map,List.mem_filter,and_assoc]

theorem single (h t) : seen h.answer.toList t=(visibleHistory h t).answer.toList := by
  cases h with
  | mk c a =>
    cases a with
    | none => rfl
    | some e =>
      cases k : e.time.through t <;> simp [seen,known,visibleHistory,Option.filter,Option.toList,k]

theorem singleton (v h t) :
    extent v h.request (seen h.answer.toList t) t=schedule v (visibleHistory h t) t := by
  rw [single];exact legacy v (visibleHistory h t) t
end Dogma.Secondary.Correspondence
