import Dogma.TeamAllocationSum
set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.Allocation

theorem ordinary (ts t p) : amount single ts t p=paid ts t p := by
  unfold amount paid
  induction receipts ts t with
  | nil => rfl
  | cons e es ih => simp [paidOn,total,rows,towards,single,sum,ih]

theorem oneRow (v s u t r ts) (h : Fair v s u t r ts)
    (e : Line) (m : e ∈ receipts ts t) : Correct v r single e := by
  obtain ⟨l,b⟩ := List.mem_filter.mp m
  obtain ⟨p,d⟩ := List.mem_filter.mp l
  obtain ⟨_,_,_,_,_,q,_,y,f,o,g⟩ := h.2.2.2.2 e p d b
  have a : access r v.header.debt.debtor [e.what.delivery.giver] y=true := by
    exact (access_iff ..).mpr ⟨_,by simp,g⟩
  simp only [Correct,rows,single,Option.getD,List.map,List.forall_mem_cons,sum]
  exact ⟨by simp,.add (by simp) .nil,rfl,⟨q,y,f,o,a⟩,by simp⟩

theorem single_iff (v s u t ask ts force n) :
    run v s u t ask ts force single=some n ↔
    Edition.Current v s u force ∧ Account.run v s u t ask ts=some n := by
  rw [result,Account.result]
  have f : amount single ts t=paid ts t := funext (ordinary ts t)
  rw [f]
  constructor
  · rintro ⟨r,a,⟨ver,h,_⟩,k⟩; exact ⟨ver,r,a,h,k⟩
  · rintro ⟨ver,r,a,h,k⟩; exact ⟨r,a,⟨ver,h,oneRow _ _ _ _ _ _ h⟩,k⟩

theorem unchanged (v s u t ask ts force) (h : Edition.Current v s u force) :
    run v s u t ask ts force single=Account.run v s u t ask ts := by
  have q (n) := (single_iff v s u t ask ts force n).trans (and_iff_right h)
  cases j : Account.run v s u t ask ts with
  | some n => exact (q n).mpr j
  | none =>
    cases k : run v s u t ask ts force single with
    | none => rfl
    | some n => have z := (q n).mp k;rw [j] at z;cases z

end Dogma.Personal.Team.Book.Account.Allocation
