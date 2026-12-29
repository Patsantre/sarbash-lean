import Dogma.RankSources
set_option autoImplicit false
namespace Dogma.Rank.Series

def Accurate (v : Measure) (c : Pact) (b : Book) :=
  b.paid≤c.junior.units ∧ b.reserved≤b.paid ∧ b.moved≤b.reserved ∧
    b.moved≤c.senior.units ∧ (∀ i, b.drawn i≤b.limit i) ∧
    (v=.account → b.reserved=c.terms.owed b.paid)

theorem beginAt (v c) : Accurate v c zero := by
  cases k : c.terms <;> simp [Accurate,zero,Split.owed,k]

theorem step (v c b e) (law : c.terms.legal=true)
    (h : Accurate v c b) (ok : Admissible c b e) : Accurate v c (enter v c b e) := by
  obtain ⟨p,r,m,s,w,h⟩ := h
  obtain ⟨_,u⟩ := ok
  cases f : e.fromReceipt with
  | none =>
    simp only [f] at u
    simp only [Accurate,enter,f]
    refine ⟨u,?_,by omega,s,?_,?_⟩
    · cases v with
      | account => rw [h rfl,exactQuota _ law];exact bound _ law _
      | payment =>
        have z := bound _ law e.cash.what.units
        simp only [addDue]
        omega
    · intro i
      exact Nat.le_trans (w i) (Nat.le_add_right ..)
    · rintro rfl;rw [h rfl,exactQuota _ law]
  | some i =>
    simp only [f] at u
    simp only [Accurate,enter,f]
    refine ⟨p,r,u.2.2,u.1,?_,h⟩
    intro k
    by_cases d : i=k
    · subst k;simpa [more] using u.2.1
    · simpa [more,d] using w k

theorem accurate (v c es t b) (h : read v c es t=some b) : Accurate v c b := by
  obtain ⟨l,_,w⟩ := (read_iff ..).mp h
  have legal := ((current ..).mp l).1.2.2.2.2.2.2.2.2.2.1
  have advance (a xs z) (seq : Sequence v c a xs z) :
      Accurate v c a → Accurate v c z := by
    induction seq with
    | done => exact id
    | next k _ ih => exact fun j => ih (step _ _ _ _ legal j k)
  exact advance _ _ _ w (beginAt ..)

def total (p : Option Key → Bool) : List Entry → Nat
  | [] => 0
  | e::es => (if p e.fromReceipt then e.cash.what.units else 0) + total p es

theorem counted {v c b es out} (h : Sequence v c b es out) :
    out.paid=b.paid+total Option.isNone es ∧
    out.moved=b.moved+total Option.isSome es ∧
    ∀ i, out.drawn i=b.drawn i+total (fun q => q==some i) es := by
  induction h with
  | done => simp [total]
  | @next b e es out _ _ ih =>
    obtain ⟨x,y,w⟩ := ih
    cases f : e.fromReceipt with
    | none =>
      simp only [total,enter,f] at x y w ⊢
      simp [x,y,w,Nat.add_assoc]
    | some i =>
      simp only [total,enter,f] at x y w ⊢
      refine ⟨by simpa using x,by simpa [Nat.add_assoc] using y,?_⟩
      intro k
      by_cases d : i=k <;> simpa [more,d,Nat.add_assoc] using w k

theorem antecedent {v c b out e post i} (pre : List Entry)
    (seq : Sequence v c b (pre++e::post) out) (j : e.fromReceipt=some i) :
    0<b.limit i ∨ ∃ a ∈ pre, a.fromReceipt=none ∧ a.cash.uid=i := by
  induction pre generalizing b with
  | nil =>
    cases seq with
    | next ok _ =>
      have g := ok.2
      simp only [j] at g
      have k := ok.1
      rcases k with ⟨x,_⟩|⟨r,_,z⟩
      · rw [j] at x;contradiction
      · have u := z.2.2.2
        left;omega
  | cons a pre ih =>
    cases seq with
    | next _ h =>
      rcases ih h with u|⟨y,m,w⟩
      · cases f : a.fromReceipt with
        | none =>
          by_cases k : a.cash.uid=i
          · exact .inr ⟨a,List.mem_cons_self ..,f,k⟩
          · exact .inl (by simpa [enter,f,more,k] using u)
        | some k => exact .inl (by simpa [enter,f] using u)
      · exact .inr ⟨y,List.mem_cons_of_mem _ m,w⟩

theorem priorReceipt {v c es t b} (h : read v c es t=some b)
    (pre post : List Entry) (e : Entry) (i : Key)
    (a : visible es t=pre++e::post) (w : e.fromReceipt=some i) :
    ∃ x ∈ pre, x.fromReceipt=none ∧ x.cash.uid=i := by
  obtain ⟨_,_,s⟩ := (read_iff ..).mp h
  rw [a] at s
  exact (antecedent pre s w).resolve_left (Nat.not_lt_zero _)

def state (c : Pact) (b : Book) : State :=
  ⟨c.junior.units-b.paid,b.reserved-b.moved,c.senior.units-b.moved,b.moved⟩

theorem balance (v c es t b) (h : read v c es t=some b) :
    Balanced c.junior.units c.senior.units (total Option.isNone (visible es t)) b.reserved
      (total Option.isSome (visible es t)) (state c b) ∧
    ∀ i, total (fun q => q==some i) (visible es t)≤b.limit i := by
  obtain ⟨p,r,m,s,w,_⟩ := accurate _ _ _ _ _ h
  obtain ⟨x,y,q⟩ := counted ((read_iff ..).mp h).2.2
  simp only [zero,Nat.zero_add] at x y q
  constructor
  · simp only [Balanced,state];omega
  · intro i
    rw [←q i]
    exact w i

end Dogma.Rank.Series
