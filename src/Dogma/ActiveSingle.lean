import Dogma.VoluntaryDelivery
import Dogma.CollectiveDemand


set_option autoImplicit false
namespace Dogma.Plural.Active.Single
open Balance

def available (u : Effect) (v : Priority) (a : FileAt) (r : Tape) (t : Moment) (p : Person) : Option Nat := do
  match ← check u v a r t p with
  | .ready n _ _ => return n
  | _ => none

theorem right (u v a r t p n) : available u v a r t p=some n ↔
    p∈a.debt.file.group.holders.ids ∧ a.due.through t=true ∧ late a (debtor a) p t=false ∧
    0<n ∧ ∃ z,evaluate u v a r t=some z ∧ z.due=n := by
  have ready : available u v a r t p=some n ↔
      ∃ b k, check u v a r t p=some (.ready n b k) := by
    unfold available
    cases check u v a r t p with
    | none => simp
    | some q => cases q <;> simp
  rw [ready]
  constructor
  · rintro ⟨b,k,h⟩
    obtain ⟨m,z,f,j,d,s,rfl,_,_⟩ := (ready_iff ..).mp h
    exact ⟨m,d,s,j,z,f,rfl⟩
  rintro ⟨m,d,s,j,z,f,rfl⟩
  exact ⟨_,_,(ready_iff ..).mpr ⟨m,z,f,j,d,s,rfl,rfl,rfl⟩⟩

theorem common {u v a r t p n} (h : available u v a r t p=some n) :
    (∀ q,available u v a r t q=some n ↔
        q∈a.debt.file.group.holders.ids ∧ late a (debtor a) q t=false) ∧
    (∀ q k,available u v a r t q=some k → n=k) ∧
    ∃ z,evaluate u v a r t=some z ∧ n+sum z.credits=a.debt.file.face := by
  obtain ⟨_,d,_,j,z,f,rfl⟩ := (right ..).mp h
  refine ⟨fun q => ?_,?_,z,f,?_⟩
  · rw [right]
    exact ⟨fun g => ⟨g.1,g.2.2.1⟩,fun g => ⟨g.1,d,g.2,j,z,f,rfl⟩⟩
  · intro q k w
    obtain ⟨_,_,_,_,s,g,rfl⟩ := (right ..).mp w
    cases Option.some.inj (f.symm.trans g)
    rfl
  · exact (conserved ((evaluate_iff ..).mp f).2).1

def signed (a : FileAt) (p i : Nat) (t : Moment) : Letter :=
  ⟨i,a.debt.file.deal,t,⟨a.debt.file.key,p,debtor a⟩⟩

theorem alone {u v a r t p n} (h : available u v a r t p=some n) (i : Key) :
    live a (debtor a) (after t) (signed a p i t)=true ∧
    (∀ w, target w a (debtor a) (after t) [signed a p i t]=.only p) := by
  obtain ⟨m,d,s,_,z,f,_⟩ := (right ..).mp h
  have pos := ((JointDuty.determined_iff ..).mp ((evaluate_iff ..).mp f).1.1).1.2.2.2
  have e : live a (debtor a) (after t) (signed a p i t)=true :=
    (live_iff ..).mpr ⟨rfl,rfl,rfl,availableShare _ _ _ _ (everyCeiling _ _ _ _ _ _ f p m) pos,d,
      by rw [show (signed a p i t).time=t from rfl,by_now];simp [Moment.through],s⟩
  refine ⟨e,fun w => ?_⟩
  have b : blocks a (debtor a) (after t) (signed a p i t) (signed a p i t)=false := by
    simp [blocks,Moment.earlier]
  simp [target,free,candidates,selected,e,b,resolve]
  <;> rfl

theorem excluded (u v a r t p) (h : p∉a.debt.file.group.holders.ids) :
    check u v a r t p=none := by
  cases x : check u v a r t p
  · rfl
  exact (h ((result ..).mp x).1).elim
end Dogma.Plural.Active.Single
