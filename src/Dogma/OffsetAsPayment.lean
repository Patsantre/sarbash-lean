import Dogma.OffsetTimelineTests
import Dogma.AllPayersRelease


set_option autoImplicit false
namespace Dogma.Plural.Against.Timeline
open Passive

def asPayment (q : Inquiry) (k : Moment) (n : Nat) : Step :=
  let f := q.a.loan.file
  ⟨q.a.said.uid,f.deal,k,⟨f.key,.paid q.a.via f.group.holders.one f.object n⟩⟩

def comparison (q : Inquiry) (k : Moment) (n : Nat) :=
  pre q ++ (asPayment q k n :: later q)

theorem recordedFor {q z} (h : run q=some z) (p : 0<z.extinguished) (k) :
    Posted q.a.loan (asPayment q k z.extinguished) q.a.via z.extinguished := by
  have c := (gate ..).mp ((gives ..).mp h).1
  have m := ((opposing_iff ..).mp c.2.1).2.1
  exact ⟨rfl,rfl,m,⟨q.a.loan.file.group.holders.one,by simp [Parties.Side.ids],rfl⟩,p⟩

theorem changes {q z} (h : run q=some z) (p : 0<z.extinguished) :
    (applied q).book=credit (prior q) q.a.via z.extinguished := by
  obtain ⟨_,rfl⟩ := (gives ..).mp h
  simp only [answer,applied] at p ⊢
  rw [if_neg (Nat.ne_of_gt p)]
  rfl

theorem sameBook {q z} (h : run q=some z) (p : 0<z.extinguished) (k) :
    process q.a.loan (start q.a.loan) (comparison q k z.extinguished)=z.debt := by
  have a := (event_iff ..).mpr (recordedFor h p k)
  rw [comparison,split_run,process,applyOne,a]
  change process q.a.loan (credit (prior q) q.a.via z.extinguished) (later q)=_
  rw [←changes h p]
  exact congrArg AccountPair.debt ((gives ..).mp h).2.symm

theorem spared {q z} (_h : run q=some z) (paid : z.debt.due=0)
    (who : List Person) (n : Nat) :
    demand q.a.loan z.debt.due who n=false := by
  rw [←Bool.not_eq_true,Passive.demand_iff,paid]
  intro w
  have k := w.2.2.2.2
  omega

theorem join {xs ys : List Step} (l : Trace.Admissible xs) (r : Trace.Admissible ys)
    (both : ∀ x∈xs,∀ y∈ys,x.uid≠y.uid ∧ x.time.earlier y.time=true) :
    Trace.Admissible (xs++ys) := by
  induction l with
  | nil => exact r
  | cons e es _ c ih =>
    rw [List.cons_append]
    refine .cons _ _ (ih (fun x m => both x (.tail _ m))) ?_
    intro y m
    rcases Joint.append.mp m with a|a
    · exact c y a
    obtain ⟨u,v⟩ := both e (.head _) y a
    exact ⟨u,(Moment.before_iff ..).mp v⟩

theorem proper {q z k} (h : run q=some z)
    (stamp : q.a.said.what.received=some k) (n : Nat) :
    Trace.Admissible (comparison q k n) := by
  obtain ⟨_,_,_,_,ord,all⟩ := (gate ..).mp ((gives ..).mp h).1
  have a : Trace.Admissible (shown q) := Trace.ordered_subset ord _
  have b : ∀ e∈shown q,e.uid≠q.a.said.uid ∧ e.time≠k := by
    intro e m
    have r := all e (List.mem_filter.mp m).1
    exact ⟨r.1,fun eq => r.2.2.1 (eq.symm ▸ stamp)⟩
  have tail : ∀ e∈later q,e∈shown q ∧ k.earlier e.time=true := by
    intro e m
    obtain ⟨r,j⟩ := List.mem_filter.mp m
    simp [earlier,stamp] at j
    exact ⟨r,((Moment.total e.time k).resolve_left (by simp [j])).resolve_left (b e r).2⟩
  apply join (Trace.ordered_subset a _) (.cons _ _ (Trace.ordered_subset a _) ?_)
  · intro x u y v
    obtain ⟨i,j⟩ := List.mem_filter.mp u
    simp [earlier,stamp] at j
    rcases List.mem_cons.mp v with rfl|m
    · exact ⟨(b x i).1,j⟩
    have w := tail y m
    refine ⟨?_,Moment.trans j w.2⟩
    intro eq
    have f := Trace.unique_id a i w.1 eq
    have g := Moment.trans j w.2
    rw [f,Moment.before_iff] at g
    omega
  · intro y m
    obtain ⟨w,g⟩ := tail y m
    exact ⟨Ne.symm (b y w).1,(Moment.before_iff ..).mp g⟩
end Dogma.Plural.Against.Timeline
