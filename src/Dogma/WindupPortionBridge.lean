import Dogma.WindupPortionResult
set_option autoImplicit false
namespace Dogma.Windup.Portions
open Cession Cession.Mail



theorem former (f u z) (p : Proper f u) (h : Posted f u z)
    (old : u.cash.what.recipient = f.sale.move.old)
    (different : f.sale.move.old ≠ f.sale.move.next) (pos : 0 < z.designated) :
    f.exhaustive = .yes ∧ z.kept + z.designated = u.cash.what.units ∧
    (z.bought = z.designated ↔ ∀ l ∈ f.inbox.letters,
       ¬ Effective f.inbox.view f.sale.move u.cash.time l) ∧
    (z.bought = 0 ↔ Fiction.priorLetter f.inbox u.cash.time f.sale.move = true) := by
  have nz : u.toBuyer ≠ some 0 := fun e => (Nat.ne_of_gt pos) (h.2.2.1 _ e)
  obtain ⟨c,_,versions⟩ := p.2.2.2.2.2 old nz
  have k := h.2.2.2.1
  have a := h.2.2.2.2.1
  have law : (∀ l ∈ f.inbox.letters, ¬ Effective f.inbox.view f.sale.move u.cash.time l) ↔
      seen f.inbox u.cash.time f.sale.move = false := by simp [← Bool.not_eq_true,notified]
  rw [law,← Fiction.prior_iff] at versions
  simp only [old,different,if_true,false_or,true_and,law] at k a
  refine ⟨c,k,?_⟩
  rw [law]
  rcases versions with left | right
  · have no : Fiction.priorLetter f.inbox u.cash.time f.sale.move = false := by
      rw [← Bool.not_eq_true]; intro v
      have y := Fiction.noticed v; rw [left] at y; cases y
    simp [left] at a
    simp [a,no,left,Nat.ne_of_gt pos]
  · have yes := Fiction.noticed right
    simp [yes] at a
    simp [a,right,yes,Nat.ne_of_gt pos,Ne.symm (Nat.ne_of_gt pos)]

def paidHere (f : File) (u : Ticket) :=
  u.toBuyer = some 0 ∧ u.cash.what.recipient = f.sale.move.old

def cutBook (f : File) (s : Share) : Book :=
  ⟨s.prior.b,f.first.entry,f.later.map Ticket.cash⟩

theorem addressed (f s u) (h : Early f s) (p : Proper f u) (old : paidHere f u) :
    Qualifies s.prior.b u.cash ∧ u.cash.time.earlier f.first.entry.when = true := by
  obtain ⟨_,eq,_,_,_,_,_,change⟩ := h
  have orig := change.2.2.1.2.2.2.1
  change f.first.obligation.creditor = f.sale.move.old at orig
  have prev := change.2.2.2.2.2.2.2.2.1
  have r := (direct_iff ..).mpr p.2.2.2.1
  refine ⟨(direct_iff ..).mp ?_,p.2.1⟩
  rw [prev]
  simp only [right,rest,← eq,Bond.direct,old.2,orig] at r ⊢
  exact r

theorem retainedAmount {f s us zs} (early : Early f s) (ok : Correct f us zs)
    (ps : ∀ u ∈ us, Proper f u) (all : ∀ u ∈ us, paidHere f u) :
    Received s.prior.b f.first.entry.when (us.map Ticket.cash) (sum Line.kept zs) ∧
    sum Line.bought zs = 0 := by
  induction ok with
  | nil => exact ⟨.start,rfl⟩
  | @cons u us z zs post _ ih =>
    obtain ⟨paid,zero⟩ := ih (fun v m => ps v (List.mem_cons_of_mem _ m))
      (fun v m => all v (List.mem_cons_of_mem _ m))
    have o := all u (by simp)
    obtain ⟨q,t⟩ := addressed _ _ _ early (ps u (by simp)) o
    have inTime : u.cash.time.through f.first.entry.when = true := by simp [Moment.through,t]
    have n := post.2.2.1 0 o.1
    have k := post.2.2.2.1
    simp only [o.2,if_true,n,Nat.add_zero] at k
    have e := post.2.2.2.2.2
    simp only [sum,zero,k,List.map_cons]
    exact ⟨.includeEvent paid inTime q,by omega⟩



theorem compatible (f r) (h : Allowed f r) (all : ∀ u ∈ f.later, paidHere f u) :
    writeOff (cutBook f r.initial) .creditor f.closeAt f.seenAt f.residual =
      some (extinguished r) ∧ keptAlive r = r.initial.acquired.b.units := by
  obtain ⟨checked,early,steps,old,buyer⟩ := h
  have docs := checked.2.2.2.2.2.2.2
  obtain ⟨got,no⟩ := retainedAmount early steps docs all
  have earlyCopy := early
  obtain ⟨record,eq,role,closed,_,_,_,ch⟩ := early
  have name : f.first.entry.entity = r.initial.prior.b.creditor := by
    rw [ch.2.2.2.2.2.2.2.2.1]
    exact role.trans (congrArg Bond.creditor eq).symm
  have tail (xs ys : List (Item Delivery)) (ord : Trace.Admissible (xs ++ ys)) :
      Trace.Admissible ys := by
    induction xs with
    | nil => exact ord
    | cons x xs ih => cases ord with | cons _ _ t _ => exact ih t
  have oldAmount : r.initial.prior.b.units - sum Line.kept r.entries = extinguished r := by
    rw [extinguished,← (settle_iff ..).mpr old]
    rfl
  refine ⟨(ceased ..).mpr ⟨?_,name,closed,checked.2.1,_,got,oldAmount⟩,?_⟩
  · refine ⟨?_,tail _ _ checked.2.2.2.1,?_⟩
    · simp only [cutBook,ch.2.2.2.2.2.2.2.2.1]
      exact record.1
    intro p hp
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp hp
    exact addressed _ _ _ earlyCopy (docs u mem) (all u mem)
  rw [keptAlive,← (settle_iff ..).mpr buyer,no]
  simp [settle]

end Dogma.Windup.Portions
