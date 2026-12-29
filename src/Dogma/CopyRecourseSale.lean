import Dogma.CopyRecourse
set_option autoImplicit false
namespace Dogma.Guarantee.Recourse.Inside.Copy

theorem bound {x v a b m} (p : report x v=some (a,b,m)) :
    m≤x.paid.what.units ∧ x.paid.what.units≤x.request.requested ∧ x.request.requested≤x.face := by
  have w : actual x=true ∧ m≤x.paid.what.units := by
    cases a
    · obtain ⟨u,_,_,_,rfl⟩ := (defect ..).mp p
      exact ⟨u,atMost ..⟩
    · obtain ⟨u,_,_,_,⟨_,rfl⟩|⟨_,rfl⟩⟩ := (ordinary ..).mp p <;> exact ⟨u,by omega⟩
  have k := w.1
  simp only [actual,Bool.and_eq_true,decide_eq_true_eq,Call.Bundle.ready_iff] at k
  exact ⟨w.2,k.2,k.1.1.1.1.2.2.2.2.2.2.2⟩


theorem conservative (x v a b m) (h : Inside.report x v=some (a,b,m))
    (k : ∀ u ∈ x.grants,u.effective≠.conflict) : report x v=some (a,b,m) := by
  have yes : x.grants.all (fun u => u.effective != .conflict)=true := by
    simpa [List.all_eq_true] using k
  cases a
  · obtain ⟨u,w,e,g,r⟩ := (Inside.defect ..).mp h
    exact (defect ..).mpr ⟨u,by simp [resolved,w,yes],includesEmpty _ e,g,r⟩
  · obtain ⟨u,w,e,g,r⟩ := (Inside.ordinary ..).mp h
    exact (ordinary ..).mpr ⟨u,by simp [resolved,w,yes],e,g,r⟩

def collect (x : File) (b : Business) (y : Extra) (u : Approach) (s : ExceptionScope) := do
  let n ← facts x b
  let (f,g,p) ← report x u
  if additional x y && separated x b y then
    some (n,f,g,p,part (text x) y.paid .sanction x.cut s x.grants)
  else none

theorem collect_iff (x b y u s n f g p q) :
    collect x b y u s=some (n,f,g,p,q) ↔
      facts x b=some n ∧ report x u=some (f,g,p) ∧
      additional x y=true ∧ part (text x) y.paid .sanction x.cut s x.grants=q ∧
      (∀ e ∈ b.history, e.uid≠y.paid.uid ∧ e.time≠y.paid.time ∧
        e.time≠x.paid.time ∧ e.time≠thenDue x) := by
  cases h : facts x b with
  | none => simp [collect,h]
  | some z =>
    cases k : report x u with
    | none => simp [collect,h,k]
    | some a =>
      obtain ⟨j,t,l⟩ := a
      cases o : additional x y <;>
        simp [collect,h,k,o,separated,and_assoc,and_left_comm,and_comm]


theorem limit {x b y u s n f g p q} (h : collect x b y u s=some (n,f,g,p,q)) :
    Trace.Admissible b.history ∧ x.paid.uid≠y.paid.uid ∧
      (∀ e ∈ b.history, e.uid≠x.request.main.demand ∧ e.uid≠x.paid.uid ∧ e.uid≠y.paid.uid) ∧
      p≤x.paid.what.units ∧ q≤y.paid.what.units ∧ p+q≤x.paid.what.units+y.paid.what.units := by
  obtain ⟨m,r,w,rfl,a⟩ := (collect_iff ..).mp h
  obtain ⟨e,_,d,_⟩ := (earned ..).mp m
  obtain ⟨_,_,_,_,_,_,_,_,_,i,_⟩ := (actualExtra ..).mp w
  simp only [terms,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at e
  exact ⟨d,Ne.symm i,fun l t => ⟨(e.2 l t).1,(e.2 l t).2,(a l t).1⟩,
    (bound r).1,atMost ..,Nat.add_le_add (bound r).1 (atMost ..)⟩

theorem sanction_iff {x b y u s n f g p q} (h : collect x b y u s=some (n,f,g,p,q))
    (m : Nat) (pos : 0<m) :
    m≤q ↔ m≤y.paid.what.units ∧
      ((∃ a ∈ x.grants,Covers (text x) y.paid .sanction x.cut .agreement m a) ∨
       (s=.common ∧ ∃ a ∈ x.grants,Covers (text x) y.paid .sanction x.cut .approval m a)) := by
  obtain ⟨_,_,_,rfl,_⟩ := (collect_iff ..).mp h
  simpa using part_iff (text x) y.paid .sanction x.cut s x.grants m pos

theorem performance_iff {x b y u s n g p q} (h : collect x b y u s=some (n,false,g,p,q))
    (m : Nat) (pos : 0<m) :
    m≤p ↔ m≤x.paid.what.units ∧
      ∃ a ∈ x.grants, ∃ t, Covers (text x) x.paid .performance x.cut t m a :=
  exception_iff ((collect_iff ..).mp h).2.1 m pos
end Dogma.Guarantee.Recourse.Inside.Copy
