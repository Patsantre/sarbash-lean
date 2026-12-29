import Dogma.ActiveDivisionShares
set_option autoImplicit false
namespace Dogma.Plural.Active.Division
open ShareBack (others)

def table (r : Receipt) :=
  settlement r.method r.effect r.p r.a r.tape r.t r.stakes r.terms r.priority

theorem throughReceipt (r ys) : table r=some ys ↔
    Entire r ∧ ∃ u xs,directed (file r) r.method r.stakes r.terms=some u ∧
      Agrees (file r) .holders u xs ∧ others r.p xs=ys := by
  simp only [table,settlement_iff,distribute_iff]
  constructor
  · rintro ⟨d,c,z,e,⟨p,a,b⟩,w⟩
    exact ⟨⟨d,c,p,z,e,a,b⟩,w⟩
  rintro ⟨⟨d,c,p,z,e,a,b⟩,w⟩
  exact ⟨d,c,z,e,⟨p,a,b⟩,w⟩

theorem implicitShare (r ys) (k : source r.method r.stakes r.terms=some none) :
    table r=some ys ↔
      ledger r=some (ordinary (file r)) ∧
      ∃ w,(part r r.p).bind Ratio.integer=some w ∧
      others r.p (equalTable (file r).group.holders.ids w)=ys := by
  have a : directed (file r) r.method r.stakes r.terms=some none := by simp [directed,k]
  rw [throughReceipt]
  constructor
  · rintro ⟨g,u,xs,h,d,i⟩
    cases Option.some.inj (a.symm.trans h)
    obtain ⟨b,j|⟨_,w,m,rfl⟩⟩ := d
    · contradiction
    have p : part r r.p=some ⟨(file r).face,(file r).group.holders.ids.length⟩ :=
      (normal _ _ _ k).mpr ⟨g,g.2.2.1,rfl,rfl⟩
    refine ⟨(ledger_iff ..).mpr ⟨g,b.1,Or.inl ⟨k,rfl⟩⟩,w,?_,i⟩
    rw [p]
    exact (integer_iff ..).mpr ⟨Nat.zero_lt_succ _,m⟩
  rintro ⟨b,w,m,i⟩
  obtain ⟨g,l,_⟩ := (ledger_iff ..).mp b
  have p : part r r.p=some ⟨(file r).face,(file r).group.holders.ids.length⟩ :=
    (normal _ _ _ k).mpr ⟨g,g.2.2.1,rfl,rfl⟩
  rw [p] at m
  have z : w*(file r).group.holders.ids.length=(file r).face :=
    ((integer_iff ⟨(file r).face,(file r).group.holders.ids.length⟩ w).mp m).2
  have v := computed (file r).group.holders.ids w
  exact ⟨g,_,_,a,⟨⟨l,v.1,v.2.trans z⟩,Or.inr ⟨rfl,w,z,rfl⟩⟩,i⟩

theorem namedShare (r xs ys) (k : source r.method r.stakes r.terms=some (some xs)) :
    table r=some ys ↔ ∃ zs,ledger r=some ⟨1,zs⟩ ∧ others r.p zs=ys := by
  rw [throughReceipt]
  constructor
  · rintro ⟨a,u,z,h,⟨b,j⟩,i⟩
    rcases j with h'|⟨rfl,_⟩
    · subst u
      obtain ⟨t,g,w⟩ := (directed_iff ..).mp h
      exact ⟨z,(ledger_iff ..).mpr ⟨a,b.1,Or.inr ⟨t,z,g,w,b,rfl⟩⟩,i⟩
    simp [directed,k] at h
  rintro ⟨z,h,i⟩
  obtain ⟨g,_,j|⟨w,t,s,n,d,e⟩⟩ := (ledger_iff ..).mp h
  · simp [k] at j
  cases e
  exact ⟨g,_,_,(directed_iff ..).mpr ⟨_,s,n⟩,⟨d,Or.inl rfl⟩,i⟩
end Dogma.Plural.Active.Division
