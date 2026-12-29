import Dogma.SecondaryBatchAnswer
set_option autoImplicit false
namespace Dogma.Secondary.Triangle.Batch.Answer
open Opposition

theorem gross {p} {a : Notice.File} {d s f} (h : ledger p (priorPrice p d s)=some f) :
    Warning.spent (Notice.relation p.x (Notice.seen a p.cut)) (portion p f) (facts d s f)=f.used := by
  have m := (balanced h).2.2.2.2.2
  obtain ⟨_,u,r,_,_,rfl⟩ := (closed ..).mp h
  change min (if true && s.prior.isSome then
    min p.x.file.relation.debt.units (d.lower-(_+_)) else p.x.file.relation.debt.units)
    (min _ (min p.x.demand.what.amount p.x.file.relation.bound))=_
  simp only [compute,previously,priorPrice,portion,resized] at m u ⊢
  cases k : s.prior.isSome <;> simp only [k,Bool.true_and,Bool.false_eq_true,if_false,if_true] at m u ⊢ <;> omega

theorem oldRight {v p a d s f z} (h : decideBill v p a d s=some (f,z)) :
    (∃ b,Notice.Attendance.acts v p a=some b ∧
      Warning.Valid (Notice.relation p.x (Notice.seen a p.cut)) (portion p f)
        .recourse (!b) (facts d s f) z) ∧
    z.gross=f.used ∧ s.q.bill.what.amount=f.used ∧ z.debtor=p.x.file.relation.debt.debtor ∧
    z.fromParty=p.x.file.relation.additional ∧ z.basis=p.actual.uid := by
  obtain ⟨l,m,x,e,r,rfl⟩ := (decision ..).mp h
  obtain ⟨_,_,_,b,k,rfl⟩ := (lawful ..).mp r
  have good := m.2.1.2.2.2.2.2.2.1
  have t : (power b (earlierRight p d).heldThen==Dogma.Evidence.yes)=(!b) := by
    cases b <;> simp [power,earlierRight,good]
  refine ⟨⟨b,k,?_⟩,gross (a:=a) l,x,rfl,rfl,rfl⟩
  unfold resolve
  rw [t]
  exact (Warning.compute_iff ..).mp rfl

theorem effect {v p a d s f z} (h : decideBill v p a d s=some (f,z)) :
    let n := retained d f
    (z.mayObject=true ↔ Notice.Attendance.acts v p a=some false) ∧
    z.net+z.challenged=f.used ∧ z.net≤p.actual.what.units ∧
    (s.prior.isSome=true → z.challenged=0) ∧
    (s.plea=none → z.net=f.used) ∧
    (z.mayObject=false → z.net=f.used) ∧
    (z.mayObject=true → s.plea.isSome=true → z.net=min f.used n) ∧
    (0<z.challenged → ∃ w,s.plea=some w ∧ Raised p d s w ∧ s.prior=none) := by
  obtain ⟨⟨b,r,y⟩,g,_,_⟩ := oldRight h
  obtain ⟨l,m,_⟩ := (decision ..).mp h
  have never := (Warning.no_double _ _ _ _ _ _ y).2.2.2.1
  obtain ⟨_,_,_,_,_,o,c,t⟩ := y
  have amount := (balanced l).2.2.1
  have actual := (balanced l).2.1
  have powerId : z.mayObject=true ↔ Notice.Attendance.acts v p a=some false := by
    simp [o,facts,r]
  refine ⟨powerId,t.trans g,by omega,never,?_,?_,?_,?_⟩
  · intro u; simp [facts,u] at c;omega
  · intro u; simp [u] at c;omega
  · intro u e
    rw [if_pos ⟨u,e⟩] at c
    change z.challenged=z.gross-retained d f at c
    omega
  · intro k
    have np : s.prior=none := by
      cases i : s.prior
      · rfl
      · exact (Nat.ne_of_gt k (never (by simp [facts,i]))).elim
    cases i : s.plea with
    | none => simp [facts,i] at c;omega
    | some w => exact ⟨w,rfl,m.2.2.2.2.2.1 w i,np⟩

end Dogma.Secondary.Triangle.Batch.Answer
