import Dogma.OffsetAsPayment
import Dogma.InsolventEvidence
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Dogma.Plural.Against.Timeline
open Passive ShareBack

theorem keepBefore {f : Step → Bool} {xs : List Step} (ys : List Step)
    (a : ∀ x∈xs,f x=true) :
    (xs++ys).filter f=xs++ys.filter f := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.cons_append,List.filter,a e (.head _)]
    exact congrArg (List.cons e) (ih (fun x m => a x (.tail _ m)))

theorem atStamp {q z k} (h : run q=some z)
    (stamp : q.a.said.what.received=some k) (n : Nat) :
    Trace.snapshot (comparison q k n) q.a.loan.file.deal k=pre q++[asPayment q k n] := by
  let f := fun e : Step => e.deal==q.a.loan.file.deal && e.time.through k
  have e : ∀ y∈pre q,f y=true := by
    intro y m
    obtain ⟨v,w⟩ := List.mem_filter.mp m
    have j := ((Trace.snapshot_iff ..).mp v).2.1
    simp [earlier,stamp] at w
    simp [f,j,Moment.through,w]
  have after : (later q).filter f=[] := by
    apply List.filter_eq_nil.mpr
    intro y m
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    have g := ((gate ..).mp ((gives ..).mp h).1).2.2.2.2.2 y (List.mem_filter.mp u).1
    have ne : y.time≠k := by
      intro m
      exact g.2.2.1 (by rw [m,stamp])
    simp [earlier,stamp] at v
    simp [f,Moment.through,v,ne]
  have atK : f (asPayment q k n)=true := by simp [f,asPayment,Moment.through]
  change (pre q++(asPayment q k n::later q)).filter f=_
  rw [keepBefore _ e,List.filter,atK]
  exact congrArg (List.append (pre q)) (congrArg (List.cons (asPayment q k n)) after)

theorem exactly {q z k} (h : run q=some z) (p : 0<z.extinguished)
    (stamp : q.a.said.what.received=some k) :
    report q.a.loan k (comparison q k z.extinguished)=some (applied q).book := by
  obtain ⟨_,v,_⟩ := (gate ..).mp ((gives ..).mp h).1
  have ok := (ready_iff ..).mpr ((opposing_iff ..).mp v).1
  have t := (Trace.ordered_iff ..).mpr (proper h stamp z.extinguished)
  have a := (event_iff ..).mpr (recordedFor h p k)
  rw [report,if_pos (by simp [ok,t]),atStamp h stamp,split_run,process,process,applyOne,a,changes h p]
  rfl

def equivalent (q : Inquiry) (own : Evidence) (terms : Terms) : Option Fraction.Entry := do
  let z ← run q
  let k ← q.a.said.what.received
  if z.extinguished=0 then none else
    return ⟨q.a.loan,q.a.via,k,comparison q k z.extinguished,own,terms⟩

theorem representation (q own u f) : equivalent q own u=some f ↔
    ∃ z k,run q=some z ∧ 0<z.extinguished ∧ q.a.said.what.received=some k ∧
    f=⟨q.a.loan,q.a.via,k,comparison q k z.extinguished,own,u⟩ := by
  simp only [equivalent,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨z,h,k,g,w⟩
    split at w
    · contradiction
    cases w
    exact ⟨z,k,h,by omega,g,rfl⟩
  · rintro ⟨z,k,h,p,g,rfl⟩
    exact ⟨z,h,k,g,by rw [if_neg (Nat.ne_of_gt p)];rfl⟩

theorem initial {q own u f} (h : equivalent q own u=some f) :
    report f.b f.t f.steps=some (applied q).book ∧
    calculate f.b f.payer f.t f.steps f.expense f.terms=
      (if !single q.a.loan (applied q).book q.a.via then some Result.outsideSingle else
        match own with
        | .yes => consequence q.a.loan.file q.a.via f.t u
        | .no => some .otherExpense
        | .conflict => some .conflictingExpense
        | .unknown => some .missing) := by
  obtain ⟨z,k,t,p,g,rfl⟩ := (representation ..).mp h
  refine ⟨exactly t p g,?_⟩
  simp only [calculate,exactly t p g,bind,Option.bind]
  cases own <;> rfl
end Dogma.Plural.Against.Timeline
