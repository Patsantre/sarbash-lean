import Dogma.SeriesCandidates
set_option autoImplicit false
namespace Dogma.Repeat.Common.Series
open Life Life.Ledger Mixed Revision Integrated

def keys (hs : List History) := hs.map (fun h => h.e.claim.source)

theorem everyKey (z f cs hs) (ok : Attached z f cs hs) :
    keys hs=cs.map Pair.Cost.source ∧
    ∀ h ∈ hs, ∃ c ∈ cs, Pair.From z (info f c) h := by
  induction ok with
  | nil => simp [keys]
  | @cons c cs h t p _ ih =>
    have same : h.e.claim.source=c.source := (Pair.matchSource _ _ _ p).2.2.1
    refine ⟨?_,?_⟩
    · change h.e.claim.source :: keys t=_
      rw [same,ih.1]; rfl
    intro a ha
    rcases List.mem_cons.mp ha with rfl|b
    · exact ⟨c,.head _,p⟩
    obtain ⟨v,u,k⟩ := ih.2 _ b
    exact ⟨v,.tail _ u,k⟩

def origin (a : Entry) := a.history.e.claim.source

theorem courseIDs (f hs u) (ok : u ∈ versions f hs) :
    u.course.map origin=keys hs := by
  have m := ((versions_iff ..).mp ok).1
  rw [←m,keys,List.map_map]
  rfl

theorem fromEntry (z f hs u) (ready : inspect z f=.ok hs) (g : u ∈ versions f hs) :
    ∃ d, duty z f.discharge=some d ∧ u.course.map origin=sources z d ∧
    u.course≠[] ∧ ∀ x ∈ u.course,
      x.history.e.obligation=d ∧ ∃ c ∈ f.costs, Pair.From z (info f c) x.history := by
  obtain ⟨d,p,non,eq,rows⟩ := (inspect_iff ..).mp ready
  obtain ⟨same,h⟩ := everyKey _ _ _ _ rows
  have k := (courseIDs _ _ _ g).trans (same.trans eq)
  refine ⟨d,p,k,fun no => non (by rw [←k,no];rfl),?_⟩
  intro x mem
  have m : x.history ∈ hs := by
    rw [←((versions_iff ..).mp g).1]
    exact List.mem_map.mpr ⟨_,mem,rfl⟩
  obtain ⟨c,inside,fr⟩ := h _ m
  have dis := (Pair.matchSource _ _ _ fr).1
  exact ⟨Option.some.inj (dis.symm.trans p),c,inside,fr⟩

theorem disjoint {i z f hs u} (r : Integrated.Recorded i z) (ready : inspect z f=.ok hs)
    (g : u ∈ versions f hs) (a b : Entry) (p : a ∈ u.course) (q : b ∈ u.course)
    (different : origin a≠origin b)
    (m n : Model.Recourse) (x : m ∈ a.history.actual.payments) (y : n ∈ b.history.actual.payments) :
    m.payment≠n.payment ∧ (f.unit=.together → m.path=n.path) := by
  obtain ⟨_,_,_,_,proof⟩ := fromEntry _ _ _ _ ready g
  obtain ⟨_,c,_,ac⟩ := proof _ p
  obtain ⟨_,d,_,bd⟩ := proof _ q
  obtain ⟨s,l,w⟩ := Pair.actual _ _ _ _ r ac m x
  obtain ⟨t,k,v⟩ := Pair.actual _ _ _ _ r bd n y
  constructor
  · intro same
    rw [same,v] at w
    have nm := (List.cons.inj w).1
    exact different (by
      unfold origin
      rw [(Pair.matchSource _ _ _ ac).2.2.1,(Pair.matchSource _ _ _ bd).2.2.1,←s,←t,nm])
  · intro together
    exact onePath _ _ ((versions_iff ..).mp g).2.1 together a b p q _ _
      (bindingPayment _ _ _ l x) (bindingPayment _ _ _ k y)

def nowPaid (xs : List Entry) :=
  xs.foldr (fun a n => a.history.actual.paid+n) 0
def limits (xs : List Entry) :=
  xs.foldr (fun a n => a.history.e.claim.limit+n) 0

theorem money (f xs) (ok : Consistent f xs) :
    nowPaid xs≤limits xs ∧
    ∀ a ∈ xs, a.history.actual.paid≤a.history.e.claim.limit ∧
      (a.history.cash.fromCreditor=0 ∨ a.history.cash.fromDebtor=0) := by
  induction ok with
  | nil => exact ⟨Nat.le_refl _,fun _ h => by contradiction⟩
  | @cons a xs v _ _ ih =>
    obtain ⟨_,_,_,s,n⟩ := v
    have bound := Pair.limit a.history f.plan a.row.rights (by rw [s];exact n)
    refine ⟨Nat.add_le_add bound.1 ih.1,?_⟩
    intro x p
    rcases List.mem_cons.mp p with rfl|q
    · exact bound
    exact ih.2 x q
end Dogma.Repeat.Common.Series
