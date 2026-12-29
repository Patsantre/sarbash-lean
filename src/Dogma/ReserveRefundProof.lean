import Dogma.ReserveRefunds
set_option autoImplicit false
namespace Dogma.Reserve.Refunds

theorem timing {x xs t z} (h : decideOn x xs t=some z) :
    z.detail.closed=true ↔
      (∃ d, x.discharge=some d ∧ d.through t=true) ∨
      x.file.pact.untilDay.earlier t=true ∧ occurs x.file.pact x.file.funding x.file.trigger t=false ∨
      0<z.detail.used ∧ (Position.owed x.file.due z.detail.used).outstanding=0 := by
  have a := ((active ..).mp ((settles ..).mp h).1).2
  have g := ((settlement_iff ..).mp a).2.2.2.2.2
  have v := no_repeat _ _ _ _ _ _ _ a
  have same : z.detail.closed=close x.file t (seen x t) z.detail.used := by
    rw [v.1]
    cases k : close x.file t (seen x t)
        (draw x.mode x.view x.file (beforeEnd t (seen x t))) <;>
      simp [k,allocate,Option.map_eq_some'] at g
    · rw [←g]
    · obtain ⟨n,_,e⟩ := g; rw [←e]
  rw [same,Position.closed_iff _ _ _ _ v.2.2]
  cases u : x.discharge with
  | none => simp [seen,u,Option.filter]
  | some d => cases p : d.through t <;> simp [seen,u,p,Option.filter]

theorem untouched {x xs t z} (h : decideOn x xs t=some z)
    (future : 0<laterPart x.file.due)
    (triggered : occurs x.file.pact x.file.funding x.file.trigger t=true)
    (alive : ∀ d, x.discharge=some d → d.through t=false) :
    z.detail.closed=false ∧ z.detail.back=0 ∧ z.paid=0 ∧ z.remaining=0 ∧
    z.detail.held+z.detail.used=x.file.funding.sent := by
  obtain ⟨m,_,_,_,_,_,v⟩ := (settles ..).mp h
  have a := ((active ..).mp m).2
  have g := ((settlement_iff ..).mp a).2.2.2.2.2
  have z0 (k) : close x.file t (seen x t) k=false := by
    rw [Bool.eq_false_iff,Ne,close_iff]
    rintro (⟨d,i,_⟩|⟨_,u⟩|⟨_,_,w⟩)
    · cases q : x.discharge with
      | none => simp [seen,q,Option.filter] at i
      | some b => simp [seen,q,Option.filter,alive _ q] at i
    · simp [triggered] at u
    · omega
  have eq := (no_repeat _ _ _ _ _ _ _ a).2.1
  simp [z0,allocate] at g
  rw [←g] at v eq ⊢
  simp at v eq ⊢;omega

theorem sameReceipt {x xs t z} (h : decideOn x xs t=some z)
    {a b : Item Receipt} (ha : a ∈ atTime xs t) (hb : b ∈ atTime xs t)
    (id : a.uid=b.uid) : a=b :=
  Trace.unique_id ((settles ..).mp h).2.1 ha hb id

theorem conservation {x xs t z} (h : decideOn x xs t=some z) :
    z.fromHolder=x.file.funding.payee ∧ z.forGiver=x.file.funding.payer ∧
    z.fromHolder≠z.forGiver ∧
    z.detail.used+z.detail.toOther+z.detail.held+z.paid+z.remaining=x.file.funding.sent := by
  obtain ⟨m,_,_,p,q,_,v⟩ := (settles ..).mp h
  have a := ((active ..).mp m).2
  have g := (given_iff ..).mp ((settlement_iff ..).mp a).1
  have eq := (no_repeat _ _ _ _ _ _ _ a).2.1
  exact ⟨p.trans g.2.2.2.2.2.1.symm,q.trans g.2.2.2.2.1.symm,by rw [p,q];exact Ne.symm g.2.1,by omega⟩

theorem withoutRedirect {x xs t z} (h : decideOn x xs t=some z)
    (rule : x.redirect=.none) (closed : z.detail.closed=true) :
    z.detail.held=0 ∧ z.detail.toOther=0 ∧
    z.paid+z.remaining=x.file.funding.sent-z.detail.used := by
  have a := ((active ..).mp ((settles ..).mp h).1).2
  rw [rule] at a
  have v := no_repeat _ _ _ _ _ _ _ a
  have f := (timing h).mp closed
  have stop : close x.file t (seen x t) z.detail.used=true := by
    rw [Position.closed_iff _ _ _ _ v.2.2]
    rcases f with ⟨u,i,j⟩|g
    · exact .inl ⟨u,by simp [seen,i,j,Option.filter],j⟩
    · exact .inr g
  rw [v.1] at stop
  obtain ⟨e,i,j⟩ := Reserve.returned _ _ _ _ _ _ a stop
  have u := ((settles ..).mp h).2.2.2.2.2.2
  exact ⟨j,i,by omega⟩
end Dogma.Reserve.Refunds
