import Dogma.ReadingAnswers
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Repeat.Pathway.Cash
open Life Life.Ledger Mixed Revision Integrated Common



def rows (b : Opening) : List Step → List FilingReview.Receipt
  | [] => []
  | r::rs => match r.kind with
    | .pay a => receipt b.history r a :: rows b rs
    | _ => rows b rs

variable {b : Opening} {t : Moment} {q : Plan} {p : Rights}
  {x z : Book} {rs : List Step}

theorem rowTape (ok : Fits b t q p x rs z) (take : x.h.e.claim=b.history.e.claim) :
    z.h.file.receipts=x.h.file.receipts ++ rows b rs := by
  induction ok with
  | empty => simp [rows]
  | @more x y z r xs step _ ih =>
    obtain ⟨_,_,_,_,rfl⟩ := step
    rw [ih ((increment x.h r).1.trans take)]
    cases h : r.kind <;> simp [rows,next,update,h,receipt,take,List.append_assoc]

theorem fixed (ok : Fits b t q p x rs z) (r : Step) (m : r ∈ rs) :
    ∃ y, Identified b t y r ∧ Allowed y.h q p r := by
  induction ok with
  | empty => cases m
  | @more x y _ a as' step _ ih =>
    rcases List.mem_cons.mp m with rfl|mem
    · exact ⟨x,step.1,step.2.1⟩
    exact ih mem

theorem member (b rs row) :
    row ∈ rows b rs ↔ ∃ r ∈ rs, ∃ a, r.kind=.pay a ∧ row=receipt b.history r a := by
  induction rs with
  | nil => simp [rows]
  | cons r rs ih =>
    cases k : r.kind <;> simp [rows,k,ih,List.mem_cons,or_and_right,exists_or]

def BoundTo (b : Opening) (r : Step) (a : Repeat.Route) (u : FilingReview.Receipt) :=
  let e := b.history.e
  r.debt=e.second.debt ∧ r.source=e.claim.source ∧ r.kind=.pay a ∧ 0<r.sum ∧
  (r.byWhom,r.toWhom)=(liable b a,e.claim.holder) ∧
  u=⟨⟨r.id,e.second.debt,r.atTime.day,r.atTime.pos,
     .paid (liable b a) e.claim.holder e.claim.debtor r.sum⟩,⟨r.id,e.claim.source,path a⟩,r.sum⟩

theorem bound (x r a) (id : Identified b t x r) (paid : r.kind=.pay a) :
    BoundTo b r a (receipt b.history r a) := by
  obtain ⟨_,_,_,d,s,m,k⟩ := id
  rw [paid] at m k
  change (_,_) = (_,_) at m
  obtain ⟨u,v⟩ := Prod.mk.inj m
  exact ⟨d,s,paid,k,m,by simp only [receipt,d,s,u,v]⟩

theorem receipt_iff (ok : Fits b t q p x rs z) (u : FilingReview.Receipt) :
    u ∈ rows b rs ↔ ∃ r ∈ rs, ∃ a, BoundTo b r a u := by
  rw [member]
  constructor
  · rintro ⟨r,m,a,n,rfl⟩
    obtain ⟨y,j,_⟩ := fixed ok r m
    exact ⟨r,m,a,bound y r a j n⟩
  rintro ⟨r,m,a,_,_,n,_,_,eq⟩
  obtain ⟨y,j,_⟩ := fixed ok r m
  exact ⟨r,m,a,n,eq.trans (bound y r a j n).2.2.2.2.2.symm⟩
end Dogma.Repeat.Pathway.Cash
