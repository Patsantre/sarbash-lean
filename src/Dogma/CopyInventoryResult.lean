import Dogma.CopyInventory



set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace Dogma.Guarantee.Recourse.Inside.Copy.Inventory
open Call.Bundle.Revision (Closed fill witness)

theorem stableReport (x xs ys) (h : Closed (leaves x) xs) (g : Closed (leaves x) ys)
    (r : lack x=true) (u : Approach) :
    report (put x xs) u=report (put x ys) u := by
  have p := (sameShape x xs h).trans r
  have q := (sameShape x ys g).trans r
  simp only [report,coverage,incompatible _ p,incompatible _ q,p,q,sameAct x xs ys h g]
  rfl

theorem stable (x xs ys) (h : Closed (leaves x) xs) (g : Closed (leaves x) ys)
    (r : lack x=true) (b d u s) :
    collect (put x xs) b d u s=collect (put x ys) b d u s := by
  simp only [collect,stableReport x xs ys h g r u]
  rfl

def read (x : File) (b : Business) (y : Extra) (u : Approach) (s : ExceptionScope) :=
  if lack x then collect (put x (fill false (leaves x))) b y u s
  else collect x b y u s

theorem allCases (x b d u s v) (r : lack x=true) :
    read x b d u s=v ↔
    ∀ ys, Closed (leaves x) ys → collect (put x ys) b d u s=v := by
  simp only [read,r,if_true]
  exact ⟨fun q ys g => (stable x ys _ g (witness false _) r b d u s).trans q,
    fun q => q _ (witness false _)⟩

theorem someCase (x b d u s v) (r : lack x=true) :
    read x b d u s=v ↔
    ∃ ys, Closed (leaves x) ys ∧ collect (put x ys) b d u s=v := by
  rw [allCases x b d u s v r]
  constructor
  · intro q
    exact ⟨_,witness false _,q _ (witness false _)⟩
  · rintro ⟨w,j,t⟩ ys k
    exact (stable x ys w k j r b d u s).trans t

theorem keep (x b d u s n f g p q) (h : collect x b d u s=some (n,f,g,p,q)) :
    read x b d u s=some (n,f,g,p,q) := by
  cases l : lack x with
  | false => simp [read,l,h]
  | true =>
    have m := ((collect_iff ..).mp h).2.1
    have r : actual x=true := by
      cases f
      · exact ((defect ..).mp m).1
      · exact ((ordinary ..).mp m).1
    simp only [actual,Bool.and_eq_true,Call.Bundle.ready_iff] at r
    have y := r.1.1.1.1.2.2.1
    exact (someCase _ _ _ _ _ _ l).mpr ⟨_,fixed _ (List.all_eq_true.mpr y),h⟩

theorem coverage_iff (x b d u s n f g p q) (r : lack x=true) :
    read x b d u s=some (n,f,g,p,q) ↔
    ∀ ys, Closed (leaves x) ys →
      facts x b=some n ∧ f=false ∧ actual (put x ys)=true ∧ resolved x=true ∧
      approved u x=g ∧ part (text x) x.paid .performance x.cut .common x.grants=p ∧
      additional x d=true ∧ part (text x) d.paid .sanction x.cut s x.grants=q ∧
      (∀ e ∈ b.history, e.uid≠d.paid.uid ∧ e.time≠d.paid.time ∧
        e.time≠x.paid.time ∧ e.time≠thenDue x) := by
  rw [allCases x b d u s _ r]
  apply forall_congr';intro ys
  apply forall_congr';intro k
  have l := (sameShape x ys k).trans r
  rw [collect_iff]
  cases f with
  | false =>
    rw [defect]
    simp only [l,true_and,and_true,and_assoc]
    rfl
  | true =>
    have e : report (put x ys) u≠some (true,g,p) := by
      intro t
      have w := (good_iff _).mpr ((ordinary ..).mp t).2.2.1
      rw [incompatible _ l] at w
      contradiction
    simp [e]

theorem amounts (x b d u s n g p q) (l : lack x=true)
    (r : read x b d u s=some (n,false,g,p,q)) (m : Nat) (pos : 0<m) :
    (m≤p ↔ m≤x.paid.what.units ∧
      ∃ a ∈ x.grants, ∃ t, Covers (text x) x.paid .performance x.cut t m a) ∧
    (m≤q ↔ m≤d.paid.what.units ∧
      ((∃ a ∈ x.grants,Covers (text x) d.paid .sanction x.cut .agreement m a) ∨
       (s=.common ∧ ∃ a ∈ x.grants,Covers (text x) d.paid .sanction x.cut .approval m a))) := by
  obtain ⟨ys,_,h⟩ := (someCase _ _ _ _ _ _ l).mp r
  exact ⟨performance_iff h m pos,sanction_iff h m pos⟩

end Dogma.Guarantee.Recourse.Inside.Copy.Inventory
