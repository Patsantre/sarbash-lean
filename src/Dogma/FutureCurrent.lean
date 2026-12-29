import Dogma.FutureGrounds
set_option autoImplicit false
namespace Dogma.Cession.Prospect

def current (a : Agreement) (d : Description) (xs : List Sale) (x : Sale)
    (v : Choice) (cut seen : Moment) (ok c : Bool) : Option Outcome := do
  let t ← whenAt a x x.born
  if Many.distinct ((stock xs t).map pair) then
    snapshot a d (sphere x xs v) x v cut seen ok c
  else none

theorem current_iff (a d xs x v cut seen ok c z) :
    current a d xs x v cut seen ok c=some z ↔
    ∃ t, whenAt a x x.born=some t ∧ Many.Distinct ((stock xs t).map pair) ∧
      snapshot a d (sphere x xs v) x v cut seen ok c=some z := by
  cases e : whenAt a x x.born <;> simp [current,e,←Many.distinct_iff]
  split <;> simp_all

theorem outsideLater (a d xs x v cut seen ok c ys t)
    (h : whenAt a x x.born=some t) (l : ∀ y∈ys, t.earlier y.born=true) :
    current a d (xs++ys) x v cut seen ok c=current a d xs x v cut seen ok c := by
  have gone : stock ys t=[] := by
    apply List.filter_eq_nil.mpr
    intro y hy hn
    have q := l y hy
    simp only [Moment.before_iff] at q
    rw [Moment.through_iff] at hn
    omega
  have eq : stock (xs++ys) t=stock xs t := by
    induction xs with
    | nil => exact gone
    | cons hd tl ih =>
      unfold stock at *
      simp only [List.cons_append,List.filter_cons,ih]
  have late : ∀ y∈sphere x ys v,t.earlier y.born=true := fun y m => l y (among _ _ _ _ m)
  simp [current,h,eq,combined,noFuture a d _ _ x v cut seen t ok c h late]

theorem entire (a d xs x v cut seen ok c z)
    (h : current a d xs x v cut seen ok c=some z) :
    ∃ t, whenAt a x x.born=some t ∧ Match d (stock xs t) x v t seen ∧
      z.part.acquired.b={x.right.b with creditor:=a.buyer} ∧
      z.part.prior.b.units=0 ∧ z.part.acquired.terms=x.right.terms := by
  obtain ⟨_,_,_,q⟩ := (current_iff ..).mp h
  obtain ⟨p,n,e,_⟩ := retainedSnapshot _ _ _ _ _ _ _ _ _ _ q
  obtain ⟨t,w,_,_,_,⟨_,_,i,m,s⟩,_⟩ := (snapshot_iff ..).mp q
  have a : x ∈ stock xs t := by
    cases v <;> simp only [stock_iff,sphere,List.mem_filter] at i ⊢
    · exact ⟨i.1.1,i.2⟩
    · exact i
    · exact ⟨i.1.1,i.2⟩
  refine ⟨t,w,⟨a,m,?_⟩,p,n,e⟩
  rcases s with r|⟨r,b⟩|r
  · exact Or.inl r
  · subst v
    exact Or.inr (Or.inl ⟨rfl,b⟩)
  exact Or.inr (Or.inr r)

theorem ordinary (a d xs x v cut seen ok c z)
    (h : current a d xs x v cut seen ok c=some z)
    (e : a.agreed.through x.born=true) (s : a.special=.ordinary) (r : a.waitUntil=none) :
    z.atStart=⟨a.seller,x.born⟩ ∧ z.acquired=⟨a.buyer,x.born⟩ ∧
    z.part.acquired.b={x.right.b with creditor:=a.buyer} := by
  obtain ⟨_,_,_,q⟩ := (current_iff ..).mp h
  exact birthSnapshot _ _ _ _ _ _ _ _ _ _ q e s r
end Dogma.Cession.Prospect
