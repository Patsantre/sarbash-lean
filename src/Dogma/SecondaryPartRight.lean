import Dogma.SecondaryPartCall
set_option autoImplicit false
namespace Dogma.Secondary.Triangle.PartCall
open Opposition Notice.Attendance

def size (p : Payment) (n : Nat) := (range p).map fun z => coverage z n

theorem possible {p n e} (a : size p n=some e) (b : Bool) :
    e.allows b=true ↔ ∃ r k,Reviewed p.x r ∧
      Allocation r.booked.principalLeft p.x.demand.what.amount (further p) p.actual.what.units k ∧
      decide (0<n ∧ n≤k)=b := by
  obtain ⟨z,g,rfl⟩ := Option.map_eq_some.mp a
  obtain ⟨_,_,r,h,rfl⟩ := (returned ..).mp g
  rw [allocation,covers _ _ _ _ _ (bound ((hearing ..).mpr h)).2.1]
  constructor
  · rintro ⟨k,m,t⟩;exact ⟨r,k,h,m,t⟩
  rintro ⟨s,k,y,m,t⟩
  have u := Option.some.inj (((hearing ..).mpr h).symm.trans ((hearing ..).mpr y))
  cases u
  exact ⟨k,m,t⟩



def chosen (v : Warning.Horizon) (p : Payment) (a : Notice.File)
    (q : Opposition.Request) (m : Objection) (k : Nat) := do
  let z ← range p
  if z.least≤k ∧ k≤z.most then
    (respond v p a k q m).map (fun e => (title p k,e))
  else none

theorem atAmount (v p a q m k t e) : chosen v p a q m k=some (t,e) ↔
    (∃ z,range p=some z ∧ z.least≤k ∧ k≤z.most) ∧
    respond v p a k q m=some e ∧ t=title p k := by
  cases h : range p with
  | none => simp [chosen,h]
  | some f =>
    cases g : respond v p a k q m <;> by_cases s : f.least≤k ∧ k≤f.most <;>
      simp [chosen,h,g,s,bind,Option.bind] <;> exact ⟨fun ⟨h,j⟩ => ⟨j,h.symm⟩,fun ⟨j,h⟩ => ⟨h.symm,j⟩⟩

structure Assessment where
  amounts : Span
  supported : Evidence
  ifSupported : Evidence
  deriving DecidableEq, Repr




def assess (v : Warning.Horizon) (p : Payment) (a : Notice.File)
    (q : Opposition.Request) (m : Objection) : Option Assessment := do
  let z ← range p
  let e ← respond v p a z.most q m
  some ⟨z,coverage z q.bill.what.amount,e⟩

theorem ordered (v p a q m r) : assess v p a q m=some r ↔
    range p=some r.amounts ∧ respond v p a r.amounts.most q m=some r.ifSupported ∧
    size p q.bill.what.amount=some r.supported := by
  obtain ⟨z,e,w⟩ := r
  cases h : range p with
  | none => simp [assess,h]
  | some f =>
    cases j : respond v p a f.most q m with
    | none =>
      simp [assess,h,j,size,bind,Option.bind]
      rintro rfl; simp [j]
    | some t =>
      simp [assess,h,j,size,bind,Option.bind]
      rintro rfl; simp [j,and_comm]

theorem allAmounts {v p a q m r} (h : assess v p a q m=some r) (k : Nat) :
    chosen v p a q m k=some (title p k,r.ifSupported) ↔
      r.amounts.least≤k ∧ k≤r.amounts.most ∧ q.bill.what.amount≤k := by
  obtain ⟨l,j,_⟩ := (ordered ..).mp h
  obtain ⟨s,⟨u,f,o,y,_,d⟩,z,g⟩ := (withinRule ..).mp j
  rw [atAmount,withinRule]
  constructor
  · rintro ⟨⟨t,k',w,b⟩,⟨_,v,_⟩,_⟩
    cases Option.some.inj (l.symm.trans k')
    exact ⟨w,b,v.2.2.2.2.1⟩
  · rintro ⟨w,b,i⟩
    exact ⟨⟨_,l,w,b⟩,⟨s,⟨u,f,o,y,i,d⟩,z,g⟩,rfl⟩

theorem condition {v p a q m r} (h : assess v p a q m=some r) :
    (r.ifSupported=.yes ↔ acts v p a=some false ∧ m.heldThen=.yes) ∧
    (r.supported=.yes ↔ q.bill.what.amount≤r.amounts.least) ∧
    r.supported.allows true=true ∧ Earlier p m := by
  obtain ⟨l,j,g⟩ := (ordered ..).mp h
  obtain ⟨_,⟨_,_,_,s,w,_⟩,y,b,t,u⟩ := (withinRule ..).mp j
  simp only [size,l,Option.map,Option.some.injEq] at g
  rw [←u,←g,t,coverage]
  refine ⟨by cases b <;> simp [power,eq_comm],?_,?_,y⟩
  · rw [Evidence.certain_iff]; simp [s,w]; exact fun _ => ⟨_,Or.inl rfl⟩
  rw [Evidence.conclude_iff]
  exact ⟨_,List.Mem.tail _ (List.Mem.head _),by simp [s,w]⟩

end Dogma.Secondary.Triangle.PartCall
