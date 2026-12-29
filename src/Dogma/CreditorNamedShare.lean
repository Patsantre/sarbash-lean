import Dogma.CreditorNamed
set_option autoImplicit false
namespace Dogma.Rank.Order.Pool.Terms.Named

theorem slice (rs : Rows) (b n) (h : Stable (rs.map Prod.fst)) (m : (b,n)∈rs) :
    rs.filter (fun z => z.1 == b) = [(b,n)] := by
  induction rs with
  | nil => cases m
  | cons z rs ih =>
    change Stable (z.1 :: rs.map Prod.fst) at h
    obtain ⟨k,d⟩ := h
    rcases List.mem_cons.mp m with rfl|q
    · have none : ∀ x∈rs, x.1 ≠ b := by
        intro x a e
        have ne := k x.1 (List.mem_map.mpr ⟨x,a,rfl⟩)
        simp [e] at ne
      have gone : rs.filter (fun z => z.1 == b) = [] := by
        clear k d ih m
        induction rs with
        | nil => rfl
        | cons x ys t =>
          have q := none x (.head _)
          simp [List.filter,Bool.eq_false_iff.mpr (mt (beq_iff_eq ..).mp q),t (fun _ i => none _ (.tail _ i))]
      simp [List.filter,gone]
    · have ne := k b (List.mem_map.mpr ⟨_,q,rfl⟩)
      have u : z.1 ≠ b := by intro e; simp [e] at ne
      simp [List.filter,Bool.eq_false_iff.mpr (mt (beq_iff_eq ..).mp u),ih d q]

theorem unique {d s xs x} (h : inspect d s = some xs) (j : x ∈ xs)
    (b) (m : b ∈ d.base.claims) : ∃ n, (b,n)∈x.rows ∧ share x.rows b = n ∧
      ∀ k, (b,k)∈x.rows → k=n := by
  obtain ⟨g,p,_⟩ := (possible_iff ..).mp ⟨xs,h,j⟩
  have v : Stable (x.rows.map Prod.fst) := p.1.1.symm ▸ g.1.2.2.2.1
  rw [←p.1.1] at m
  obtain ⟨⟨a,n⟩,i,rfl⟩ := List.mem_map.mp m
  refine ⟨n,i,?_,?_⟩
  · simp only [share,slice _ _ _ v i,total,Nat.add_zero]
  intro k q
  have eq := (slice _ _ _ v q).symm.trans (slice _ _ _ v i)
  exact (Prod.mk.inj (List.cons.inj eq).1).2

theorem exactAmount {d s xs x} (h : inspect d s = some xs) (j : x ∈ xs)
    (b n) (m : Clause.atom (Test.right b n n) ∈ d.clauses) :
    (b,n) ∈ x.rows ∧ (b.creditor,d) ∈ s := by
  obtain ⟨g,_,ok⟩ := (possible_iff ..).mp ⟨xs,h,j⟩
  have i : b∈d.base.claims := g.2 _ m
  have z : n ≤ share x.rows b ∧ share x.rows b ≤ n := ok _ m
  obtain ⟨k,t,r,_⟩ := unique h j b i
  have e : k=n := by omega
  exact ⟨e ▸ t,(voters g b i).1⟩

end Dogma.Rank.Order.Pool.Terms.Named
