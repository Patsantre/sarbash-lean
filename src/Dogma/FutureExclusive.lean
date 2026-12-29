import Dogma.FutureNamed
set_option autoImplicit false
namespace Dogma.Cession.Prospect.Named

theorem exclusive (v : Choice) (single : v≠.each) (t a d xs x cut seen ok c ps n u)
    (h : take (.birth t) a d xs x v cut seen ok c ps n=some u)
    (y cut' seen' ok' c' ps' n' u')
    (j : take (.birth t) a d xs y v cut' seen' ok' c' ps' n'=some u') : x=y := by
  have g := ((answered ..).mp h).1
  have q := ((answered ..).mp j).1
  cases v with
  | each => contradiction
  | one =>
    have m := oneName g.2.2.2
    have r := oneName q.2.2.2
    exact m.2.2 y r.1 r.2.1
  | byEntry i f k =>
    have ax := (selectedAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h).2.1
    have ay := (selectedAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j).2.1
    let l := (stock xs t).filter (fun z => ref z==i)
    have m : x∈selected d l := (series_iff ..).mpr ⟨g.2.2.2.2.2.1,g.2.2.2.2.2.2.1⟩
    have r : y∈selected d l := (series_iff ..).mpr ⟨q.2.2.2.2.2.1,q.2.2.2.2.2.2.1⟩
    exact uniqueRef g.2.2.2.2.1 m r (ax.trans ay.symm)

theorem immediately (f a d xs x v cut seen ok c ps n u)
    (h : take f a d xs x v cut seen ok c ps n=some u)
    (b : a.agreed.through x.born=true) (o : a.special=.ordinary) (w : a.waitUntil=none) :
    u.acquired.date=x.born ∧ u.atStart=⟨a.seller,x.born⟩ ∧ u.acquired.party=a.buyer := by
  obtain ⟨i,_,_,_,_,_,_,_,_,_,s,r⟩ := dated _ _ _ _ _ _ _ _ _ _ _ _ _ h
  exact ⟨Option.some.inj (i.symm.trans (Prospect.immediately _ _ b o w)),s,r⟩



def byContract (p : Factory.Period) (f : At) (a : Agreement) (d : Description)
    (xs : List Factory.Contract) (x : Factory.Contract) (r : Factory.Price)
    (v : Choice) (cut seen : Moment) (ok c : Bool) (ps : Live.Payments) (n : Nat) := do
  let u ← whenAt a (Factory.bill x) x.time
  let identify := match f with | .transfer => u | .birth t => t
  if decide (x∈xs) && Factory.included a x p && Factory.clean (Factory.byDate xs u) &&
    Factory.sameCurrency a p d r xs identify x then
    take f a (Factory.describe d r) (Factory.basket a p xs) (Factory.bill x) v cut seen ok c ps n
  else none

theorem sold (p f a d xs x r v cut seen ok c ps n z)
    (h : byContract p f a d xs x r v cut seen ok c ps n=some z) :
    x∈xs ∧ Factory.included a x p=true ∧ Factory.Correct (Factory.byDate xs z.acquired.date) ∧
      z.part.acquired.b.key=x.what.claim ∧ z.part.acquired.b.deal=x.deal ∧
      z.part.acquired.b.source=x.uid ∧ z.part.acquired.b.debtor=x.what.client ∧
      z.part.acquired.b.object=.money x.what.currency ∧ z.part.acquired.b.creditor=a.buyer ∧
      ∃ w,Live.assess a (Factory.bill x) z.acquired.date seen ps=some w ∧
        w.credited+z.part.prior.b.units+z.part.acquired.b.units=x.what.price := by
  simp only [byContract,bind,Option.bind_eq_some] at h
  obtain ⟨u,b,h⟩ := h
  split at h
  · next e =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,Factory.clean_iff] at e
    obtain ⟨q,_,_,_,_,w,j,y,s,_⟩ := dated _ _ _ _ _ _ _ _ _ _ _ _ _ h
    have g : u=z.acquired.date := Option.some.inj (b.symm.trans q)
    rw [g] at e
    refine ⟨e.1.1.1,e.1.1.2,e.1.2,?_,?_,?_,?_,?_,?_,w,j,s⟩ <;> rw [y] <;> rfl
  contradiction

end Dogma.Cession.Prospect.Named
