import Dogma.TermClusterLaw

set_option autoImplicit false
namespace Dogma.Conditions.Relation.TermCluster

open Cluster (Layout Result localRows others)

theorem content_key (p b c) (h : Content p b c) : c.key = b.key := by
  rcases h with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl

theorem scope (x a p) (h : InScope x a p) :
    a.changed = .endRight ∨ a.changed = .endDeal :=
  h.1.imp_right And.left

def Position (x : Layout) (a : Term) (w : Watch) (p : Annex) (c : Bond) :=
  ((¬ ∃ z, Grounded a w z) ∧ c ∈ localRows x a.deal) ∨
  ((∃ z, Grounded a w z) ∧ a.changed = .endRight ∧
    ∃ b ∈ others x a.deal, b.key ∉ p.drop ∧ Content p b c)

theorem position_iff (v x a w p d r) (h : run v x a w p d = some r) (c) :
    c ∈ r.localRows ↔ Position x a w p c := by
  unfold Position
  cases e : r.cause with
  | none =>
    obtain ⟨ok,no,eq⟩ := (pending_iff ..).mp ⟨h,e⟩
    rw [eq,Cluster.described _ _ ok.2.2.1 c]
    simp only [no, not_false_eq_true, true_and, false_and, or_false]
    rcases scope _ _ _ ok.1 with k|k <;> simp [Result.localRows,k,Joint.append]
  | some z =>
    obtain ⟨ok,g,eq⟩ := (fired_iff ..).mp ⟨h,e⟩
    have yes : ∃ t, Grounded a w t := ⟨z,g⟩
    rw [eq]
    simp only [yes, not_true_eq_false, false_and, true_and, false_or]
    rcases scope _ _ _ ok.1 with k|k <;> simp [Result.localRows,residue,k,row_iff]



theorem atKey (v x a w p d r) (h : run v x a w p d = some r)
    (b : Bond) (m : b ∈ localRows x a.deal) (c : Bond) (key : c.key = b.key) :
    c ∈ r.localRows ↔
    ((¬ ∃ z, Grounded a w z) ∧ c = b) ∨
    ((∃ z, Grounded a w z) ∧ a.changed = .endRight ∧ b.key ≠ x.target.key ∧
      b.key ∉ p.drop ∧ Content p b c) := by
  have u := ((run_iff ..).mp h).1.2.2.1.2.2.2.1
  rw [position_iff _ _ _ _ _ _ _ h, Position]
  refine or_congr (and_congr_right' ⟨fun i => Cluster.singleKey _ u i m key,?_⟩)
    (and_congr_right' (and_congr_right' ⟨?_,?_⟩))
  · rintro rfl
    exact m
  · rintro ⟨t,i,k,f⟩
    have h' := List.mem_filter.mp i
    have eq := Cluster.singleKey _ u h'.1 m ((content_key _ _ _ f).symm.trans key)
    subst t
    exact ⟨(bne_iff_ne ..).mp h'.2,k,f⟩
  · rintro ⟨i,k,f⟩
    exact ⟨b,List.mem_filter.mpr ⟨m,(bne_iff_ne ..).mpr i⟩,k,f⟩



theorem lost_iff (v x a w p d r) (h : run v x a w p d = some r)
    (b : Bond) (m : b ∈ localRows x a.deal) :
    (¬ ∃ c ∈ r.localRows, c.key = b.key) ↔
    (∃ z, Grounded a w z) ∧ (a.changed = .endDeal ∨
      b.key = x.target.key ∨ b.key ∈ p.drop) := by
  have atB := atKey _ _ _ _ _ _ _ h b m
  constructor
  · intro no
    have fired : ∃ z, Grounded a w z := by
      cases e : r.cause with
      | none =>
        have wait := ((pending_iff ..).mp ⟨h,e⟩).2.1
        exact False.elim (no ⟨b,(atB b rfl).mpr (.inl ⟨wait,rfl⟩),rfl⟩)
      | some z => exact ⟨z,((fired_iff ..).mp ⟨h,e⟩).2.1⟩
    refine ⟨fired,?_⟩
    rcases scope _ _ _ ((run_iff ..).mp h).1.1 with k|k
    · by_cases same : b.key = x.target.key
      · exact .inr (.inl same)
      by_cases cut : b.key ∈ p.drop
      · exact .inr (.inr cut)
      have f : Content p b (revise p b) := (revise_iff ..).mp rfl
      have e := content_key _ _ _ f
      exact False.elim (no ⟨_,(atB _ e).mpr (.inr ⟨fired,k,same,cut,f⟩),e⟩)
    exact .inl k
  · rintro ⟨fired,why⟩ ⟨c,i,key⟩
    rcases (atB c key).mp i with ⟨wait,_⟩ | ⟨_,k,diff,keep,_⟩
    · exact wait fired
    rcases why with all | same | cut
    · rw [all] at k
      contradiction
    · exact diff same
    exact keep cut



theorem simultaneous (v x a w p d r) (h : run v x a w p d = some r)
    (k : Key) (chosen : k ∈ p.drop) :
    k ≠ x.target.key ∧
    ((¬ ∃ c ∈ r.localRows, c.key = x.target.key) ↔ ∃ z, Grounded a w z) ∧
    ((¬ ∃ c ∈ r.localRows, c.key = k) ↔ ∃ z, Grounded a w z) := by
  have ok := ((run_iff ..).mp h).1
  obtain ⟨b,m,e,diff,rfl⟩ := ok.1.2.2.1 k chosen
  have first : x.target ∈ localRows x a.deal := by
    apply (Cluster.described _ _ ok.2.2.1 _).mpr
    exact Or.inl ⟨by rcases scope _ _ _ ok.1 with t|t <;> simp [t],rfl⟩
  have second : b ∈ localRows x a.deal := List.mem_filter.mpr ⟨m,(beq_iff_eq ..).mpr e⟩
  rw [lost_iff _ _ _ _ _ _ _ h x.target first, lost_iff _ _ _ _ _ _ _ h b second]
  simp [chosen,diff]



theorem alteration (v x a w p d r) (h : run v x a w p d = some r)
    (b : Bond) (m : b ∈ localRows x a.deal) (n : Nat)
    (edit : p.alter = some (b.key,n)) :
    0 < n ∧ b.units ≠ n ∧ ∀ c : Bond, c.key = b.key →
    (c ∈ r.localRows ↔ ((¬ ∃ z, Grounded a w z) ∧ c = b) ∨
      ((∃ z, Grounded a w z) ∧ c = {b with units := n})) := by
  have ok := ((run_iff ..).mp h).1
  obtain ⟨keep,pos,t,i,u,diff,key,size⟩ := ok.1.2.2.2 _ _ edit
  have eq := Cluster.singleKey _ ok.2.2.1.2.2.2.1
    (List.mem_filter.mpr ⟨i,(beq_iff_eq ..).mpr u⟩) m key
  subst t
  have kind : a.changed = .endRight := by
    rcases ok.1.1 with k|⟨_,empty⟩
    · exact k
    rw [empty] at edit
    contradiction
  refine ⟨pos,size,?_⟩
  intro c same
  rw [atKey _ _ _ _ _ _ _ h b m c same, ← revise_iff]
  simp [kind,diff,keep,revise,edit,eq_comm (a := c)]

theorem survives_iff (v x a w p d r) (h : run v x a w p d = some r) :
    (∃ c, c ∈ r.localRows) ↔
    (¬ ∃ z, Grounded a w z) ∨ (a.changed = .endRight ∧
      ∃ b ∈ x.opening, b.deal = a.deal ∧ b.key ≠ x.target.key ∧ b.key ∉ p.drop) := by
  constructor
  · rintro ⟨c,i⟩
    rcases (position_iff _ _ _ _ _ _ _ h c).mp i with ⟨wait,_⟩ | ⟨_,k,b,m,n,_⟩
    · exact .inl wait
    obtain ⟨b0,deal,key⟩ := (Cluster.other_iff ..).mp m
    exact .inr ⟨k,b,b0,deal,key,n⟩
  · intro g
    cases e : r.cause with
    | none =>
      obtain ⟨_,_,eq⟩ := (pending_iff ..).mp ⟨h,e⟩
      exact ⟨x.target,by simp [eq,Result.localRows]⟩
    | some z =>
      have yes : ∃ t, Grounded a w t := ⟨z,((fired_iff ..).mp ⟨h,e⟩).2.1⟩
      rcases g with no|⟨k,b,m,u,i,n⟩
      · exact False.elim (no yes)
      exact ⟨revise p b,(position_iff _ _ _ _ _ _ _ h _).mpr
        (.inr ⟨yes,k,b,(Cluster.other_iff ..).mpr ⟨m,u,i⟩,n,(revise_iff ..).mp rfl⟩)⟩

theorem otherDeal (v x a w p d r) (h : run v x a w p d = some r)
    (c : Bond) (ne : c.deal ≠ a.deal) :
    c ∈ r.book x a.deal ↔ c ∈ x.opening := by
  have no : c ∉ r.localRows := by
    intro i
    rcases (position_iff _ _ _ _ _ _ _ h c).mp i with ⟨_,m⟩ | ⟨_,_,b,m,_,k⟩
    · exact ne (eq_of_beq (List.mem_filter.mp m).2)
    have same := ((Cluster.other_iff ..).mp m).2.1
    rcases k with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> exact ne same
  simp [Result.book, Joint.append, no, Cluster.outside, List.mem_filter, ne]

def holds (v : Source) (x : Layout) (a : Term) (w : Watch) (p : Annex) (d : File)
    (q : Outstanding.Request) :=
  (run v x a w p d).map fun r =>
    r.localRows.any fun b => b.deal == q.deal && b.key == q.key && b.matches q.body

theorem holds_iff (v x a w p d q) : holds v x a w p d q = some true ↔
    Admissible v x a w p d ∧ ∃ b, Position x a w p b ∧
    b.deal = q.deal ∧ b.key = q.key ∧
    Owes b q.body.against q.body.byWhom q.body.conduct q.body.object q.body.quantity := by
  cases h : run v x a w p d with
  | none => simp [holds, h, (none_iff ..).mp h]
  | some r =>
    have ok := ((run_iff ..).mp h).1
    simp [holds, h, ok, List.any_eq_true, position_iff _ _ _ _ _ _ _ h, demand_iff, and_assoc]




theorem oneTarget (v x a w r) (h : Cluster.run v x a w = some r)
    (live : ∃ c, c ∈ r.localRows) (b c : Bond)
    (m : b ∈ localRows x a.deal) (n : c ∈ localRows x a.deal)
    (ne : b.key ≠ c.key) : b ∈ r.localRows ∨ c ∈ r.localRows := by
  have no : ¬ (a.changed = .endDeal ∧ ∃ z, Grounded a w z) := by
    rintro ⟨k,hit⟩
    have eq := ((Cluster.survives _ _ _ _ _ h (Or.inr k) hit).mp live).1
    rw [k] at eq
    contradiction
  have keep (t : Bond) (i : t ∈ localRows x a.deal) (diff : t.key ≠ x.target.key) :
      t ∈ r.localRows := by
    obtain ⟨j,u⟩ := List.mem_filter.mp i
    exact (Cluster.otherRight _ _ _ _ _ h t (eq_of_beq u) diff).mpr ⟨j,no⟩
  by_cases k : b.key = x.target.key
  · exact Or.inr (keep c n (fun e => ne (k.trans e.symm)))
  exact Or.inl (keep b m k)



def entire (a : Term) (permitted agreed : Bool) : Term :=
  {a with changed := .endDeal, permitted := permitted, agreed := agreed}

theorem choices (x a w p d f z permit agree) (k : a.changed = .endRight) :
    (run .commentary x a w p d =
      some ⟨some z,none,remaining p (others x a.deal),none⟩ ∧
     run .commentary x (entire a permit agree) w plain f = some ⟨some z,none,[],none⟩) ↔
    Admissible .commentary x a w p d ∧ permit = true ∧ agree = true ∧
    Consent x (entire a permit agree) w plain f ∧
    Grounded a w z := by
  constructor
  · rintro ⟨part,all⟩
    obtain ⟨ok,g,_⟩ := (fired_iff ..).mp ⟨part,rfl⟩
    have second := ((run_iff ..).mp all).1.2
    exact ⟨ok,second.2.2.1.2.1,second.2.2.1.2.2,second.1,g⟩
  · rintro ⟨ok,allow,accept,s,g⟩
    have old := ok.2.2
    have good : Cluster.Valid x (entire a permit agree) := by
      simpa [Cluster.Valid,entire,k] using old.1
    have ready : Admissible .commentary x (entire a permit agree) w plain f :=
      ⟨(suitable_iff ..).mp (by simp [suitable,entire,plain,EventKeys.distinct]),
        s,good,⟨Or.inl rfl,allow,accept⟩,old.2.2⟩
    have same : Grounded (entire a permit agree) w z := by cases z <;> exact g
    exact ⟨((fired_iff ..).mpr ⟨ok,g,by simp [residue,k]⟩).1,
      ((fired_iff ..).mpr ⟨ready,same,rfl⟩).1⟩



theorem onlyRow (x a w p d f z permit agree) (k : a.changed = .endRight)
    (one : localRows x a.deal = [x.target]) :
    (run .commentary x a w p d = some ⟨some z,none,[],none⟩ ∧
     run .commentary x (entire a permit agree) w plain f = some ⟨some z,none,[],none⟩) ↔
    Admissible .commentary x a w p d ∧ permit = true ∧ agree = true ∧
    Consent x (entire a permit agree) w plain f ∧
    Grounded a w z := by
  simpa [others,one,remaining] using choices x a w p d f z permit agree k

end Dogma.Conditions.Relation.TermCluster
