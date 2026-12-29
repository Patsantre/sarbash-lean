import Dogma.ActiveDivisionShares



set_option autoImplicit false
namespace Dogma.Plural.Active.Division.Interim
open ShareBack (byPerson)

inductive When where
  | asReceived | finalOnly
  deriving Repr, DecidableEq

structure Snapshot where
  due : Nat
  credited : Nat
  excess : Nat
  table : Option Sheet
  deriving Repr, DecidableEq

def sheet (r : Receipt) (n : Nat) : Sheet :=
  ⟨(file r).group.holders.ids.length,equalTable (file r).group.holders.ids n⟩

def calculate (w : When) (r : Receipt) : Option Snapshot := do
  let z ← evaluate r.effect r.priority r.a r.tape r.t
  let n := sum z.credits
  if !wholeThing r.a.debt && Foreign.money (file r).object &&
     (file r).group.holders.member r.p && source r.method r.stakes r.terms==some none &&
     decide (0<n) && byPerson r.p z.credits==n then
    some ⟨z.due,n,z.excess,if w==When.asReceived || z.due==0 then some (sheet r n) else none⟩
  else none

def Basis (r : Receipt) (z : Passive.Book) :=
  evaluate r.effect r.priority r.a r.tape r.t=some z ∧ wholeThing r.a.debt=false ∧
    (∃ c,(file r).object=.money c) ∧ r.p∈(file r).group.holders.ids ∧
    source r.method r.stakes r.terms=some none ∧
    0<sum z.credits ∧ byPerson r.p z.credits=sum z.credits

def mayDivide (w : When) (z : Passive.Book) := w=When.asReceived ∨ z.due=0

theorem outcome (w r s) : calculate w r=some s ↔ ∃ z,Basis r z ∧
    s.due=z.due ∧ s.credited=sum z.credits ∧ s.excess=z.excess ∧
    ((mayDivide w z ∧ s.table=some (sheet r (sum z.credits))) ∨
      (¬mayDivide w z ∧ s.table=none)) := by
  cases e : evaluate r.effect r.priority r.a r.tape r.t with
  | none => simp [calculate,e,Basis]
  | some z =>
    cases s
    by_cases h : w=When.asReceived ∨ z.due=0 <;>
      simp [calculate,bind,Option.bind,e,Basis,mayDivide,h,Foreign.money_iff,
        Parties.member_iff,and_assoc] <;> intros
    · rcases h with h|h <;> simp [h,eq_comm]
    · have x := (not_or.mp h)
      simp [x.1,x.2,eq_comm]

theorem outside {w r s} (h : calculate w r=some s) :
    s.due+s.credited=(file r).face ∧
    s.credited+s.excess=total (scope r.a r.tape r.t).handovers ∧
    ∀ p n,Single.available r.effect r.priority r.a r.tape r.t p=some n → n=s.due := by
  obtain ⟨z,u,d,c,x,_⟩ := (outcome ..).mp h
  obtain ⟨balance,all⟩ := conserved ((evaluate_iff ..).mp u.1).2
  rw [d,c,x]
  refine ⟨balance,by simpa [start,sum] using all,?_⟩
  intro p n k
  obtain ⟨_,_,_,_,z',a,m⟩ := (Single.right ..).mp k
  cases Option.some.inj (u.1.symm.trans a)
  exact m.symm

theorem fixed {w r s z} (h : calculate w r=some s) (k : s.table=some z) :
    0<z.scale ∧ z.scale=(file r).group.holders.ids.length ∧
    sum z.rows=s.credited*z.scale ∧
    (∀ p n,(p,n)∈z.rows ↔ p∈(file r).group.holders.ids ∧ n=s.credited) := by
  obtain ⟨_,_,_,c,_,⟨_,b⟩|⟨_,b⟩⟩ := (outcome ..).mp h
  · cases Option.some.inj (b.symm.trans k)
    rw [c]
    exact ⟨Nat.zero_lt_succ _,rfl,(computed ..).2,by
      intro p n
      simp [sheet,equalTable]
      exact ⟨fun ⟨_,m,g,j⟩ => ⟨g ▸ m,j.symm⟩,fun u => ⟨_,u.1,rfl,u.2.symm⟩⟩⟩
  simp [b] at k

theorem sameCash {r x y} (h : calculate .asReceived r=some x)
    (k : calculate .finalOnly r=some y) :
    x.due=y.due ∧ x.credited=y.credited ∧ x.excess=y.excess ∧
    x.table=some (sheet r x.credited) ∧
    ((x.due=0 ∧ y.table=x.table) ∨ (0<x.due ∧ y.table=none)) := by
  obtain ⟨z,u,d,c,a,t⟩ := (outcome ..).mp h
  obtain ⟨z',u',d',c',a',t'⟩ := (outcome ..).mp k
  cases Option.some.inj (u.1.symm.trans u'.1)
  simp [mayDivide] at t t'
  simp only [d,c,a,d',c',a',t]
  rcases t' with h|h
  · exact ⟨trivial,trivial,trivial,trivial,Or.inl h⟩
  exact ⟨trivial,trivial,trivial,trivial,Or.inr ⟨Nat.pos_of_ne_zero h.1,h.2⟩⟩

theorem atFull {w r s} (h : calculate w r=some s) (closed : s.due=0) :
    ledger r=s.table ∧ s.table=some (ordinary (file r)) := by
  have n : s.credited=(file r).face := by simpa [closed] using (outside h).1
  obtain ⟨z,⟨e,u,m,p,k,_,v⟩,d,c,_,result⟩ := (outcome ..).mp h
  have q : z.due=0 := d ▸ closed
  have amount : sum z.credits=(file r).face := c.symm.trans n
  have table : s.table=some (ordinary (file r)) := by
    rw [amount] at result
    exact (result.resolve_right (fun r => r.1 (Or.inr q))).2
  refine ⟨?_,table⟩
  rw [table, ledger_iff]
  have a : Frame (file r) :=
    ((JointDuty.determined_iff ..).mp ((evaluate_iff ..).mp e).1.1).1
  exact ⟨⟨u,m,p,z,e,q,v.trans amount⟩,a,Or.inl ⟨k,rfl⟩⟩

end Dogma.Plural.Active.Division.Interim
