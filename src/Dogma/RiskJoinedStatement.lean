import Dogma.RiskJoinedBalance


set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Dogma.Indemnify.Dossier.Group.SaleFile.Litigation.Suits
open Recovery (sum)

private def Unique (xs : List Wire) := Many.Distinct (xs.map Item.uid)

private theorem ordered {xs : List Wire} (h : Trace.Admissible xs) : Unique xs := by
  induction h with
  | nil => exact .nil
  | cons x xs _t s ih =>
    refine Many.Distinct.cons ?_ ih
    intro m
    obtain ⟨y,p,e⟩ := List.mem_map.mp m
    exact (s y p).1 e.symm

private theorem skip {as bs cs : List Wire} (h : Unique (as ++ (bs ++ cs))) :
    Unique (as ++ cs) := by
  induction as with
  | nil =>
    change Unique (bs ++ cs) at h
    induction bs with
    | nil => exact h
    | cons x xs ih =>
      cases h with
      | cons _ t => exact ih t
  | cons x xs ih =>
    cases h with
    | cons a t =>
      refine Many.Distinct.cons ?_ (ih t)
      intro m
      obtain ⟨y,p,e⟩ := List.mem_map.mp m
      refine a (List.mem_map.mpr ⟨y,Joint.append.mpr ?_,e⟩)
      rcases Joint.append.mp p with k|k
      · exact .inl k
      · exact .inr (Joint.append.mpr (.inr k))

private theorem keepPayments (rs : List Row) (as : List Wire)
    (h : Unique (as ++ rs.bind transfers)) :
    Unique (as ++ wired rs) := by
  induction rs generalizing as with
  | nil => exact h
  | cons r rs ih =>
    let ps := r.caseFile.payments
    let os := r.caseFile.recovery.other
    change Unique (as ++ ((ps ++ os) ++ rs.bind transfers)) at h
    rw [List.append_assoc ps os,← List.append_assoc as ps] at h
    change Unique (as ++ (ps ++ wired rs))
    rw [← List.append_assoc]
    exact ih _ (skip h)

private theorem takeOne {xs : List Wire} {e : Wire} (h : Unique xs) (p : e ∈ xs) :
    ∃ ys : List Wire, Unique ys ∧ e ∉ ys ∧ sum xs = e.what.units + sum ys ∧
      ∀ y, y ∈ xs ↔ y = e ∨ y ∈ ys := by
  induction xs with
  | nil => cases p
  | cons x xs ih =>
    cases h with
    | cons a t =>
      rcases List.mem_cons.mp p with rfl|m
      · exact ⟨_,t,fun k => a (List.mem_map.mpr ⟨_,k,rfl⟩),rfl,fun _ => List.mem_cons⟩
      obtain ⟨ys,d,out,s,v⟩ := ih t m
      refine ⟨x::ys,Many.Distinct.cons ?_ d,?_,?_,?_⟩
      · intro z
        obtain ⟨w,g,e⟩ := List.mem_map.mp z
        exact a (List.mem_map.mpr ⟨_,(v w).mpr (.inr g),e⟩)
      · intro z
        rcases List.mem_cons.mp z with rfl|q
        · exact a (List.mem_map.mpr ⟨_,m,rfl⟩)
        · exact out q
      · rw [sum,sum,s]; omega
      · intro y
        rw [List.mem_cons,List.mem_cons,v]
        exact or_left_comm

private theorem count {xs ys : List Wire} (a : Unique xs) (b : Unique ys)
    (same : ∀ w, w ∈ xs ↔ w ∈ ys) : sum xs = sum ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (List.not_mem_nil y ((same y).mpr (List.mem_cons_self ..)))
  | cons x xs ih =>
    cases a with
    | cons p t =>
      obtain ⟨zs,d,n,s,v⟩ := takeOne b ((same x).mp (List.mem_cons_self ..))
      rw [sum,s]
      have e : sum xs = sum zs := by
        apply ih t d
        intro w
        have k := same w
        rw [List.mem_cons,v] at k
        by_cases l : w = x
        · subst w
          exact ⟨fun r => False.elim (p (List.mem_map.mpr ⟨_,r,rfl⟩)),fun r => False.elim (n r)⟩
        · simpa only [l,false_or] using k
      rw [e]

theorem everyWire {b rs v} (h : answer b = some (rs,v)) :
    v.used + v.surplus = sum (b.marks.map Prod.snd) := by
  have s := ((answer_iff _ _ _).mp h).1
  rw [(balance h).2.2]
  have t := keepPayments b.rows [] s.2.2.2.2.2.2.1
  apply count t (ordered s.2.2.2.2.2.2.2.2.1)
  intro w
  rw [List.nil_append,wired,Joint.collect,List.mem_map]
  constructor
  · rintro ⟨r,p,a⟩
    exact ⟨_,(entry s (key r) w).mpr ⟨_,p,rfl,a⟩,rfl⟩
  · rintro ⟨⟨i,x⟩,p,rfl⟩
    obtain ⟨r,m,_,a⟩ := (entry s i x).mp p
    exact ⟨_,m,a⟩

end Dogma.Indemnify.Dossier.Group.SaleFile.Litigation.Suits
