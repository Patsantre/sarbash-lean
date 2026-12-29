import Dogma.ConditionalBirth



set_option autoImplicit false
namespace Dogma.Conditions.Birth
open Trials

inductive Edge where | future | inclusive
  deriving DecidableEq, Repr

def window (v : Edge) (a b : Moment) :=
  if v=.future then a.earlier b else a.through b

def demand (v : Edge) (s : Source) (p : Promise) (xs : List (Item Incident)) (t : Moment)
    (q : Demand) :=
  ask s p xs t q && xs.any fun e =>
    e.deal==p.fee.deal && e.what==.win p.fee.debtor p.contest &&
    window v p.signed e.time && e.time.through t

theorem window_iff (v a b) : window v a b=true ↔
    a.earlier b=true ∨ (v=.inclusive ∧ a=b) := by
  cases v <;> simp [window,Moment.through,or_comm]

theorem demand_iff_edge (v s p xs t q) :
    demand v s p xs t q=true ↔
    s = .commentary ∧ binding p t = true ∧ Trace.Admissible (through xs t) ∧
    (∃ e ∈ xs, e.deal=p.fee.deal ∧ e.what=.win p.fee.debtor p.contest ∧
      (p.signed.earlier e.time=true ∨ v=.inclusive ∧ p.signed=e.time) ∧
      e.time.through t=true) ∧
    Owes p.fee q.against q.byWhom q.conduct q.object q.quantity := by
  simp only [demand,Bool.and_eq_true,ask_iff,List.any_eq_true,beq_iff_eq,window_iff,and_assoc]
  constructor
  · rintro ⟨a,b,c,_,d,w⟩; exact ⟨a,b,c,w,d⟩
  · rintro ⟨a,b,c,⟨e,u,g,w,h,k⟩,d⟩
    refine ⟨a,b,c,⟨e,u,g,w,?_,k⟩,d,e,u,g,w,h,k⟩
    simp only [Moment.through,Bool.or_eq_true,beq_iff_eq]
    exact h.elim Or.inr (fun m => Or.inl m.2)

theorem inclusive_iff (s p xs t q) :
    demand .inclusive s p xs t q=true ↔ ask s p xs t q=true := by
  simp only [demand_iff_edge,ask_iff,Moment.through,Bool.or_eq_true,beq_iff_eq,
    true_and,or_comm]

def race (v : Edge) (signed : Moment) (xs : List (Item Incident)) :=
  demand v .commentary {success with signed:=signed} xs ⟨5,0⟩ success.fee.answer

def later (who := 10) : Item Incident := {victory 4 who with time:=⟨4,1⟩,uid:=9}

theorem examples :
    race .future ⟨3,9⟩ [victory 4]=true ∧
    race .future ⟨4,0⟩ [victory 4]=false ∧
    race .inclusive ⟨4,0⟩ [victory 4]=true ∧
    race .inclusive ⟨4,1⟩ [victory 4]=false ∧
    race .future ⟨4,0⟩ [later]=true ∧
    race .future ⟨4,0⟩ [victory 4,later 8]=false ∧
    demand .future .commentary success [victory 4] ⟨5,0⟩
       {success.fee.answer with quantity:=21}=false := by decide

end Dogma.Conditions.Birth
