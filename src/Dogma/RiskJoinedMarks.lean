import Dogma.RiskJoinedSuits



set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Indemnify.Dossier.Group.SaleFile.Litigation.Suits

theorem entry {b : Book} (s : Sound b) (i e) :
    (i,e) ∈ b.marks ↔ ∃ r ∈ b.rows, key r = i ∧ e ∈ r.caseFile.payments := by
  obtain ⟨_,_,_,_,_,_,_,_,_,f,g⟩ := s
  have h : (i,e) ∈ b.marks ↔ (i,e) ∈ received b := ⟨f _ , g _⟩
  rw [h,received,Joint.collect]
  simp [marked,List.mem_map,and_comm,and_left_comm,and_assoc]

theorem onlyMark {xs : List Mark} (h : Trace.Admissible (xs.map Prod.snd))
    {i j x y} (p : (i,x) ∈ xs) (q : (j,y) ∈ xs) (u : x.uid = y.uid) :
    i = j ∧ x = y := by
  induction xs with
  | nil => cases p
  | cons m rest ih =>
    cases h with
    | cons _ _ t sep =>
      rcases List.mem_cons.mp p with ep|a <;> rcases List.mem_cons.mp q with eq|c
      · exact Prod.mk.inj (ep.trans eq.symm)
      · subst m
        exact False.elim ((sep y (List.mem_map.mpr ⟨_,c,rfl⟩)).1 u)
      · subst m
        exact False.elim ((sep x (List.mem_map.mpr ⟨_,a,rfl⟩)).1 u.symm)
      · exact ih t a c

theorem noDouble {b r t} {x y : Wire} (s : Sound b) (p : r ∈ b.rows)
    (q : t ∈ b.rows) (e : x ∈ r.caseFile.payments) (f : y ∈ t.caseFile.payments)
    (u : x.uid = y.uid) : key r = key t ∧ x = y := by
  have a := (entry s (key r) x).mpr ⟨_,p,rfl,e⟩
  have c := (entry s (key t) y).mpr ⟨_,q,rfl,f⟩
  exact onlyMark s.2.2.2.2.2.2.2.2.1 a c u

theorem noExpenseTwice {b r t} {x y : Loss} (s : Sound b) (p : r ∈ b.rows)
    (q : t ∈ b.rows) (u : x ∈ expenses r) (v : y ∈ expenses t) (a : x.unit = y.unit) :
    x = y :=
  Indemnify.oneRecord s.2.2.2.2.2.1 (Joint.collect.mpr ⟨_,p,u⟩) (Joint.collect.mpr ⟨_,q,v⟩) a

theorem payments {b r} (h : Checked b r) :
    ∀ x ∈ r.caseFile.payments, x.time.through b.date.cut=true ∧
      Qualifies (obligation r.caseFile.facts.terms 0) x := by
  obtain ⟨_,_,t,_,_,_,_,a,_⟩ := h
  have f := ((inspected _ _).mp a).1
  simp only [admissible,Bool.and_eq_true] at f
  have pay := f.1.1.2
  simp only [Recovery.supportedBy,Bool.and_eq_true,List.all_eq_true,
    Moment.inside,direct_iff] at pay
  intro x m
  have d := pay.1.1.2 x m
  rw [← t]
  exact ⟨d.1.2,d.2⟩

theorem cash {b r} (h : Checked b r) :
    paid r.caseFile = Recovery.sum r.caseFile.payments := by
  have p := payments h
  rw [← h.2.2.1] at p
  unfold paid
  generalize r.caseFile.payments = xs at p ⊢
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have a := p x (List.mem_cons_self ..)
    rw [volume,if_pos ⟨a.1,(direct_iff _ _).mpr a.2⟩,Recovery.sum,ih]
    exact fun y m => p y (List.mem_cons_of_mem _ m)

end Dogma.Indemnify.Dossier.Group.SaleFile.Litigation.Suits
