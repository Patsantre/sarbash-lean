import Dogma.GuaranteeClosing


set_option autoImplicit false
namespace Dogma.Guarantee.End.Accord.Closing
open Review (point)
theorem path {a b c : Moment} (h : a.through b=true) (i : b.through c=true) :
    a.through c=true := by
  simp only [Moment.through_iff] at *
  omega
theorem extendsTo {g a t u c} (h : Mutual g a t c) (e : (point c.received).through u=true) :
    Mutual g a u c :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,e,h.2.2.2.2.2⟩

def Act (x : File) (t : Moment) := Renounced x t ∨ Agreed {x.source with cut:=t}

theorem forward {x t u} (h : Act x t) (p : t.through u=true) : Act x u := by
  rcases h with ⟨a,ha,b,c,d,e⟩|⟨a,ha,b⟩
  · exact .inl ⟨a,ha,b,c,d,path e p⟩
  · exact .inr ⟨a,ha,extendsTo b (path b.2.2.2.2.1 p)⟩

theorem beforehand {x t u} (h : Act x t) (p : consistent x=true)
    (c : Condition x u) : Condition x t := by
  rcases c with y|⟨a,ha,b⟩
  · exact Or.inl y
  have before : priorClause x a=true := by
    simpa [ha,Option.all] using ((Bool.and_eq_true ..).mp p).2
  refine Or.inr ⟨a,ha,extendsTo b ?_⟩
  rcases h with ⟨w,j,_,_,_,e⟩|⟨w,j,m⟩
  · have y := ((Bool.and_eq_true ..).mp before).1
    simp only [j,Option.all,Bool.and_eq_true] at y
    exact path (by simp [Moment.through,y.1]) e
  · have y := ((Bool.and_eq_true ..).mp before).2
    change x.source.assent=some w at j
    simp only [j,Option.all,Bool.and_eq_true] at y
    exact path (by simp [Moment.through,y.1]) m.2.2.2.2.1

theorem persists {r x t u} (h : ByChoice r x t) (p : consistent x=true) (e : t.through u=true) :
    ByChoice r x u := by
  refine ⟨forward h.1 e,?_⟩
  rcases h.2 with ⟨w,j,m⟩|⟨i,b⟩
  · apply Or.inl
    obtain ⟨q,v,f,z,o,k⟩ := (restore_iff ..).mp m
    exact ⟨w,j,(restore_iff ..).mpr ⟨q,v,f,z,o,path k e⟩⟩
  · exact .inr ⟨i,fun a => b (beforehand h.1 p a)⟩

theorem asideImplies {r x e} (h : aside r x e=true) (p : consistent x=true) :
    (text x.source).last<x.source.cut.day ∨ ByChoice r x x.source.cut := by
  have a := (Bool.and_eq_true ..).mp h
  have y : e.time.through x.source.cut=true := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp a.1).1).2
  rcases (Bool.or_eq_true ..).mp a.2 with q | w
  · have z : (text x.source).last<e.time.day := of_decide_eq_true q
    rw [Moment.through_iff] at y
    exact .inl (by omega)
  · exact .inr (persists ((choice_iff ..).mp w) p y)
end Dogma.Guarantee.End.Accord.Closing
