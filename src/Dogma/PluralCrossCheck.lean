import Dogma.PluralCompatible
import Dogma.PluralCommonDivision
import Dogma.PluralIdeal
set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace Dogma.Plural.External.Schedule.Sharing
open Active Inside

theorem preserved (r : Inside.Demand) (a) (h : Inside.basis r=some a) :
    ∃ n,ticks r.x.c r.d r.receiver=some n ∧ Valid r.x ∧
    ∀ z,World r.x z → a=actual r n z := by
  obtain ⟨n,t,v,c⟩ := (contribution ..).mp (samePart _ _ _ _ _ h)
  exact ⟨n,t,v,fun z g => (c z g).symm⟩

theorem formerDivision (r p y) (h : Inside.reimburse r p=some y) :
    reimburse .divisible r p=some y := by
  obtain ⟨m,e⟩ := (Inside.due ..).mp h
  obtain ⟨u,j,b,c⟩ := (Inside.allocated ..).mp e
  obtain ⟨a,⟨f,t,g,s,d⟩,w⟩ := (Inside.distributed ..).mp j
  obtain ⟨n,k,v,z⟩ := preserved _ _ f
  refine (due ..).mpr ⟨m,n,k,v,fun r' l => ⟨u,?_,b,c⟩⟩
  refine (planned ..).mpr ⟨a,⟨z r' l,t,s,g,?_⟩,w⟩
  rcases d with d|d
  · exact .inl d
  exact .inr (Nat.sub_eq_zero_iff_le.mp ((enough _ _ _ _ k v).mp d _ (respects _ _ _ _ l)))

theorem formerIdeal (r p y) (h : Ideal.reimburse r p=some y) :
    reimburse .ideal r p=some y := by
  obtain ⟨m,u,j,b,c⟩ := (Ideal.due ..).mp h
  obtain ⟨a,⟨f,t,g,s,d⟩,w⟩ := (Ideal.fromReceipt ..).mp j
  obtain ⟨n,k,v,z⟩ := preserved _ _ f
  obtain rfl := Option.some.inj (k.symm.trans d)
  exact (due ..).mpr ⟨m,n,k,v,fun r' l => ⟨u,
    (planned ..).mpr ⟨n,⟨z r' l,t,s,g,rfl⟩,w⟩,b,c⟩⟩

theorem singleAccount (f) (r : Inside.Demand) (d : Person) (p) (q : fromAll r.x.c=true)
    (i : about r.x.c r.d r.receiver=true) (j : about r.x.c d r.receiver=true) :
    reimburse f r p=reimburse f {r with d:=d} p := by
  have e (n) : share f r p n=share f {r with d:=d} p n := by
    funext z
    simp only [share,table,condition,actual,left,credited,forAmount,(payerSide _ _ _ _ q i j).1]
  simp only [reimburse,part,measuredAt,(samePayers _ _ _ _ q i j).2,e]
end Dogma.Plural.External.Schedule.Sharing
