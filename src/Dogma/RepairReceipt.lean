import Dogma.RepairOrder





set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.Receipt
open Actor (Frame Same Employment actor)

def delivered (q : Foreign.Tender) (accepted : Bool) :=
  (q.frame.same && accepted &&
    (actor q.frame.jobs q.frame.principal q.frame.proposal==q.frame.principal.debtor ||
      Foreign.taken q accepted))

def append (c : Default) (q : Foreign.Tender) (accepted : Bool) :=
  if accepted then
    {c with history:=c.history++[q.frame.proposal]} else c

theorem included (q b) : delivered q b=true ↔
    Same q.frame ∧ b=true ∧
      (q.frame.proposal.what.giver=q.frame.principal.debtor ∨
       (∃ j∈q.frame.jobs,Actor.Service j q.frame.principal q.frame.proposal) ∨
       Foreign.taken q b=true) := by
  simp [delivered,Actor.same_iff,Actor.own_act,or_assoc,and_assoc]

theorem kept (c q) : append c q false=c := by simp [append,delivered]

theorem excluded (c : Default) (e : Item Delivery) (r j g t)
    (p : e∈c.history) (a : e.time.through t=true)
    (v : Qualifies c.q.debt (creditedAs c.q.debt e)) :
    consider r c j g t=false := by
  rw [←Bool.not_eq_true,remedy]
  exact fun h => h.1.2.2.2.2.2.2 e p a v

theorem actual (c : Default) (q : Foreign.Tender) (b r j g t)
    (m : c.q.debt=q.frame.principal) (d : delivered q b=true)
    (a : q.frame.proposal.time.through t=true) :
    consider r (append c q b) j g t=false := by
  have h := ((included ..).mp d).1.1
  rw [append,if_pos ((included ..).mp d).2.1]
  apply excluded _ q.frame.proposal _ _ _ _ (by simp [Dogma.Joint.append]) a
  change Qualifies c.q.debt (creditedAs c.q.debt q.frame.proposal)
  rw [m]
  exact h

theorem outsider (c : Default) (q : Foreign.Tender) (b r j g t)
    (m : c.q.debt=q.frame.principal) (d : Foreign.taken q b=true)
    (a : q.frame.proposal.time.through t=true) :
    consider r (append c q b) j g t=false := by
  obtain ⟨_,e,k⟩ := (Foreign.receipt_iff ..).mp d
  exact actual _ _ _ _ _ _ _ m ((included ..).mpr ⟨e,k,.inr (.inr d)⟩) a

theorem staff (c : Default) (q : Foreign.Tender) (r j g t)
    (m : c.q.debt=q.frame.principal) (h : Same q.frame)
    (d : ∃ z∈q.frame.jobs,Actor.Service z q.frame.principal q.frame.proposal)
    (a : q.frame.proposal.time.through t=true) :
    consider r (append c q true) j g t=false :=
  actual _ _ _ _ _ _ _ m ((included ..).mpr ⟨h,rfl,.inr (.inl d)⟩) a
end Dogma.Redress.Replacement.Repair.Receipt
