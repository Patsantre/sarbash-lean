import Dogma.ConditionalClusterLaw
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Conditions.Relation.Cluster

def pairLayout (x : Document) : Layout := ⟨x.one,x.opening,x.revised⟩
def expand (r : Report) : Result := ⟨r.cause,r.one,r.two.toList,r.available⟩

theorem originalPair (x a) (h : Relation.Valid x a) :
    Valid (pairLayout x) a ∧ others (pairLayout x) a.deal=[x.two] := by
  obtain ⟨⟨m,n,i,j,side⟩,d,_,whereTo,l,ban,alt⟩ := h
  have convert (b) (o : monetary b=true) : Regular b := by
    obtain ⟨a,_,c,t,_⟩ := (monetary_iff ..).mp o
    exact ⟨c,a,t⟩
  have one : Related x.one x.one := ⟨convert _ m,rfl,Or.inl ⟨rfl,rfl⟩⟩
  have two : Related x.one x.two := by
    refine ⟨convert _ n,i.symm,?_⟩
    rcases side with ⟨p,q⟩ | ⟨p,q⟩
    · exact .inl ⟨p.symm,q.symm⟩
    exact .inr ⟨q.symm,p.symm⟩
  have u : x.one≠x.two := fun g => j (congrArg Bond.key g)
  have k : localRows (pairLayout x) a.deal=localBook x a.deal := rfl
  have v : (pairLayout x).target=x.one := rfl
  have edit : a.changed=.alter →
      0<(pairLayout x).revised ∧ (pairLayout x).revised≠(pairLayout x).target.units := alt
  refine ⟨⟨convert _ m,d,?_,?_,?_,Or.inl whereTo,ban,edit⟩,?_⟩
  · intro b y
    rw [k] at y
    unfold Listed at l
    split at l
    · simp [l] at y; subst b; exact two
    rcases l with l|l <;> simp [l] at y <;> rcases y with rfl|rfl <;> assumption
  · rw [k,←EventKeys.distinct_iff]
    unfold Listed at l
    split at l
    · simp [l,EventKeys.distinct]
    rcases l with l|l <;> simp [l,EventKeys.distinct,j,Ne.symm j]
  · rw [k,v]
    unfold Listed at l
    split
    · rename_i b; rw [if_pos b] at l; simp [l,j]
    rename_i b; rw [if_neg b] at l; rcases l with l|l <;> simp [l]
  · rw [others,k,v]
    unfold Listed at l
    have diff : (x.two.key != x.one.key)=true := (bne_iff_ne ..).mpr (Ne.symm j)
    split at l
    · simp [l,diff]
    rcases l with l|l <;> simp [l,diff]

theorem old (v x a w r) (h : Relation.run v x a w=some r) :
    run v (pairLayout x) a w=some (expand r) := by
  obtain g := ((Relation.run_iff ..).mp h).1
  obtain ⟨j,k⟩ := originalPair _ _ g.1
  have gate := (gate_iff v (pairLayout x) a w).mpr ⟨j,g.2⟩
  simp only [Relation.run,(Relation.gate_iff ..).mpr g,if_true,Option.some.injEq] at h
  rw [run,if_pos gate,←h]
  cases t : a.changed <;> cases trigger a w <;>
    simp [transform,expand,original,applyCause,t,k,show (pairLayout x).target=x.one by rfl,show (pairLayout x).revised=x.revised by rfl]

theorem oldBook (v x a w r) (h : Relation.run v x a w=some r) :
    (run v (pairLayout x) a w).map (fun z => z.book (pairLayout x) a.deal)=
      some (r.book x a.deal) := by
  rw [old _ _ _ _ _ h]; rfl

theorem oldExercise (v x a w r) (h : Relation.run v x a w=some r) (e) :
    exercise v (pairLayout x) a w e=Relation.exercise v x a w e := by
  rw [exercise,Relation.exercise,old _ _ _ _ _ h,h]; rfl



def holds (v : Source) (x : Layout) (a : Term) (w : Watch) (q : Outstanding.Request) :=
  (run v x a w).map fun r =>
    r.localRows.any fun b => b.deal==q.deal && b.key==q.key && b.matches q.body

theorem holds_iff (v x a w q) : holds v x a w q=some true ↔
    ∃ r, Ready v x a w ∧ Rule x a w r ∧ ∃ b ∈ r.localRows,
      b.deal=q.deal ∧ b.key=q.key ∧
      Owes b q.body.against q.body.byWhom q.body.conduct q.body.object q.body.quantity := by
  have eq (r) := run_iff v x a w r
  have ex : ∀ r, (Ready v x a w ∧ Rule x a w r) ↔ run v x a w=some r := fun r => (eq r).symm
  simp only [←and_assoc,ex]
  cases j : run v x a w <;> simp [holds,j,List.any_eq_true,demand_iff,and_assoc]

theorem oldHolds (v x a w r) (h : Relation.run v x a w=some r) (q) :
    holds v (pairLayout x) a w q=Relation.claim v x a w q := by
  rw [holds,Relation.claim,old _ _ _ _ _ h,h]; rfl

end Dogma.Conditions.Relation.Cluster
