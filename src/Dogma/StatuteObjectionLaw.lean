import Dogma.StatuteObjection
set_option autoImplicit false
namespace Dogma.Cession.InterestShare.Law
open Mail Defence



theorem preservation {d s} (u : Recorded d s) :
    s.prior.b.creditor=d.move.old ∧ s.acquired.b.creditor=d.move.next ∧
    d.move.old≠d.move.next ∧ s.acquired.b.key=d.original.b.key ∧
    s.acquired.b.debtor=d.original.b.debtor ∧ s.prior.b.key=d.original.b.key ∧
    s.prior.b.debtor=d.original.b.debtor ∧ Foreign.cashBond d.original.b=true := by
  obtain ⟨⟨_,pay,_⟩,a,r,_,m,_,_,_,suitable,_,lo,hi,_⟩ := u
  have shape := sameRightAfter _ _ _ _ ((Mail.checked ..).mp r).2
    (fun y j => pay y (List.mem_filter.mp j).1)
  have money := (Foreign.cashBond_iff ..).mpr suitable.1
  have first : s.prior.b.creditor=d.move.old := by rw [lo]; exact m.2.2.2.1
  refine ⟨first,by rw [hi],m.2.2.2.2.1,?_⟩
  rw [lo,hi,shape]
  rw [shape] at money
  exact ⟨rfl,rfl,rfl,rfl,money⟩

set_option maxHeartbeats 850000 in
theorem roles (d v q a) (e : decideFor d v q=some a) (i : Side) :
    let f := calendar d
    opposed f a.share v q i=true ↔
      (q.barrier.against=f.move.old ∧ OriginalCase f v q i) ∨
      (q.barrier.against=f.move.next ∧ BuyerCase f q i) := by
  let f := calendar d
  obtain ⟨valid,book,_⟩ := (decideFor_iff ..).mp e
  have data : a.share.prior.b.creditor=f.move.old ∧ a.share.acquired.b.creditor=f.move.next ∧
      f.move.old≠f.move.next ∧ a.share.acquired.b.key=f.original.b.key ∧
      a.share.acquired.b.debtor=f.original.b.debtor ∧ a.share.prior.b.key=f.original.b.key ∧
      a.share.prior.b.debtor=f.original.b.debtor ∧ (delay f q).money=true :=
    preservation book
  obtain ⟨old,buyer,different,key,debtor,key',debtor',money⟩ := data
  have valid : Valid f v q := valid
  change opposed f a.share v q i=true ↔
    (q.barrier.against=f.move.old ∧ OriginalCase f v q i) ∨
    (q.barrier.against=f.move.next ∧ BuyerCase f q i)
  rw [opposed_iff]
  by_cases first : q.barrier.against=f.move.old
  · cases i <;> cases t : follows v q.kind <;>
      simp [Exempt,Prevented,OnSide,CanPlead,Existing,initial,beginAt,plea,OriginalCase,
        InterestShare.Grounds,Interest,first,different,valid.1,valid.2.2.1,old,buyer,key,key',debtor,debtor',
        money,←follows_iff,t,and_assoc,and_left_comm,and_comm]
  · cases i <;>
      simp [Exempt,Prevented,OnSide,CanPlead,Existing,initial,beginAt,plea,BuyerCase,
        InterestShare.Grounds,Interest,first,valid.1,valid.2.2.1,old,buyer,key,key',debtor,debtor',
        money,and_assoc,and_left_comm,and_comm]

theorem bases_iff (d v q a) (e : decideFor d v q=some a) (z : Pair) :
    let f := calendar d
    a.objection=z ↔ Assessed (Travels v q.kind) (weights a.share v a.thenBase)
      (fun i => (q.barrier.against=f.move.old ∧ OriginalCase f v q i) ∨
                (q.barrier.against=f.move.next ∧ BuyerCase f q i)) z := by
  let f := calendar d
  have res := ((decideFor_iff ..).mp e).2.2.2.2.2
  have ans : assess (follows v q.kind) (weights a.share v a.thenBase)
      (opposed f a.share v q)=a.objection :=
    (assess_iff _ _ (follows_iff ..) _ _ _ (opposed_iff f a.share v q) _).mpr res.2.2.2.2.2.2
  dsimp only
  rw [←ans]
  exact assess_iff _ _ (follows_iff ..) _ _ _ (roles _ _ _ _ e) _

end Dogma.Cession.InterestShare.Law
